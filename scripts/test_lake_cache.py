#!/usr/bin/env python3
"""Test Lake cache service selection with local builds and a loopback HTTP server.

Run after `lake build cache`: python3 scripts/test_lake_cache.py
No production service or remote dependency is used.
"""

import functools
import http.server
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading


REPO = Path(__file__).resolve().parents[1]
CACHE = REPO / ".lake/build/bin" / ("cache.exe" if os.name == "nt" else "cache")


def run(cwd, env, *args, check=True):
    result = subprocess.run(
        args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, timeout=120,
    )
    if check and result.returncode:
        raise AssertionError(f"{' '.join(map(str, args))}\n{result.stdout}")
    return result


def service_config(root):
    return (
        '[[cache.service]]\nname = "mathlib-lakecache"\ntype = "s3"\n'
        + "artifactEndpoint = " + json.dumps(root + "/artifacts") + "\n"
        + "revisionEndpoint = " + json.dumps(root + "/revisions") + "\n"
    )


def test(root, server_root, requests, endpoint):
    toolchain = (REPO / "lean-toolchain").read_text().strip()
    slug = re.sub(r"[^A-Za-z0-9._-]", "-", toolchain)
    empty_config = root / "empty.toml"
    empty_config.write_text("")
    env = dict(os.environ, LAKE_CONFIG=str(empty_config), LAKE_NO_CACHE="true",
               LAKE_ARTIFACT_CACHE="true", LAKE_CACHE_DIR=str(root / "producer-cache"),
               MATHLIB_NO_CACHE_ON_UPDATE="1", MATHLIB_USE_LAKE_CACHE="0")
    source = root / "mathlib"
    source.mkdir()
    (source / "lean-toolchain").write_text(toolchain + "\n")
    (source / "Mathlib.lean").write_text("def cachedValue : Nat := 42\n")
    (source / "lakefile.lean").write_text(
        'import Lake\nopen Lake DSL\npackage mathlib\nlean_lib Mathlib\n'
        'cache_service «mathlib-lakecache» :=\n'
        f'  CacheService.downloadService "{endpoint}/package/artifacts"\n'
        f'    "{endpoint}/package/revisions"\n'
    )
    run(source, env, "lake", "update")
    run(source, env, "git", "init", "--quiet", "--template=")
    run(source, env, "git", "add", "Mathlib.lean", "lakefile.lean", "lean-toolchain",
        "lake-manifest.json")
    run(source, env, "git", "-c", "user.name=cache-test", "-c",
        "user.email=cache-test@example.invalid", "-c", "commit.gpgsign=false",
        "-c", "core.hooksPath=", "commit", "--quiet", "-m", "fixture")
    rev = run(source, env, "git", "rev-parse", "HEAD").stdout.strip()
    run(source, env, "lake", "build", "Mathlib", "-o", "outputs.jsonl")
    run(source, env, "lake", "cache", "stage", "outputs.jsonl", "staged")
    for location in ["package", "custom"]:
        remote = server_root / location
        artifacts = remote / "artifacts/mathlib4/mathlib" / slug
        revisions = remote / "revisions/mathlib4/mathlib" / slug / rev
        artifacts.mkdir(parents=True)
        revisions.mkdir(parents=True)
        shutil.copyfile(source / "staged/outputs.jsonl", revisions / f"{rev}.jsonl")
        for artifact in (source / "staged").iterdir():
            if artifact.name != "outputs.jsonl":
                shutil.copyfile(artifact, artifacts / (artifact.name.split(".")[0] + ".art"))

    custom_config = root / "custom.toml"
    custom_config.write_text(service_config(endpoint + "/custom"))
    for location in ["package", "custom"]:
        for partial in [False, True]:
            label = f"{location}-{'partial' if partial else 'full'}"
            project = root / label
            project.mkdir()
            (project / "lean-toolchain").write_text(toolchain + "\n")
            (project / "Check.lean").write_text(
                "import Mathlib\nexample : cachedValue = 42 := rfl\n")
            (project / "lakefile.toml").write_text(
                'name = "consumer"\n[[lean_lib]]\nname = "Check"\n'
                '[[require]]\nname = "mathlib"\n'
                f'git = {json.dumps(str(source))}\nrev = "{rev}"\n')
            consumer_env = dict(env, LAKE_NO_CACHE="false",
                                LAKE_CACHE_DIR=str(root / (label + "-cache")),
                                LAKE_CONFIG=str(custom_config if location == "custom"
                                                else empty_config))
            run(project, consumer_env, "lake", "update")
            requests.clear()
            args = ["lake", "env", str(CACHE), "get", "--lake-cache"]
            if partial:
                args.append("Check")
            run(project, consumer_env, *args)
            assert any(p.startswith(f"/{location}/revisions/") for p in requests), requests
            assert bool(any("/artifacts/" in p for p in requests)) != partial, requests
            assert all(p.startswith(f"/{location}/") for p in requests), requests
            requests.clear()
            built = run(project, consumer_env, "lake", "build", "Check").stdout
            assert not re.search(r"\bBuilt Mathlib(?:\s|$)", built), built
            assert re.search(r"\b(Fetched|Unpacked) Mathlib(?:\s|$)", built), built
            assert bool(any("/artifacts/" in p for p in requests)) == partial, requests
            assert all(p.startswith(f"/{location}/") for p in requests), requests
            print(f"PASS: {label}", flush=True)

    # A broken override must fail, rather than silently read the package's default service.
    custom_config.write_text(service_config(endpoint + "/custom").replace(
        "revisionEndpoint =", "revisionEndpointTypo ="))
    requests.clear()
    failed = run(project, consumer_env, "lake", "env", str(CACHE), "get", "--lake-cache",
                 check=False)
    assert failed.returncode != 0 and not requests, failed.stdout
    print("PASS: invalid service configuration fails before transfer", flush=True)


def main():
    if not CACHE.is_file():
        raise SystemExit("Run lake build cache first")
    with tempfile.TemporaryDirectory(prefix="lake-cache-test-") as tmp:
        root = Path(tmp)
        server_root = root / "remote"
        server_root.mkdir()
        requests = []

        class Handler(http.server.SimpleHTTPRequestHandler):
            def do_GET(self):
                requests.append(self.path)
                super().do_GET()

            def log_message(self, *_args):
                pass

        handler = functools.partial(Handler, directory=str(server_root))
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                test(root, server_root, requests, f"http://127.0.0.1:{server.server_port}")
            finally:
                server.shutdown()
                thread.join()


if __name__ == "__main__":
    main()
