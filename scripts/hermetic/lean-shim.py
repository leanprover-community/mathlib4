#!/usr/bin/python3 -I
"""Per-module write confinement for `lean`.

Lake runs this script in place of `lean` (see `make-sysroot.sh`). The script runs the
real `lean` inside a landrun sandbox. The only writable directory in that sandbox is a
private scratch directory. After `lean` exits, the script copies the module's outputs
from the scratch directory to the paths that Lake asked for.

Result: code that runs while module `M` elaborates can change the outputs of `M` only.

The landrun binary is `bin/hermetic-landrun` in the shim sysroot. `make-sysroot.sh`
puts it there, so the build step's own sandbox can execute it.

Environment (set by the trusted workflow, inherited through Lake):
  HERMETIC_RO_PATHS      colon-separated paths that `lean` can read and execute.
                         Paths that do not exist are ignored.
  HERMETIC_SCRATCH       directory for the private scratch directories.
                         Default: `$PWD/.lake/hermetic-scratch`.
  HERMETIC_LANDRUN_ARGS  extra landrun arguments, separated by spaces.
"""

import errno
import os
import shutil
import signal
import stat
import sys
import tempfile

EXIT_BAD_OUTPUT = 97
EXIT_NO_SANDBOX = 98


def landrun_command(landrun, read_paths, priv, command):
    """The landrun command line: read `read_paths`, write `priv`, nothing else."""
    cmd = [landrun] + os.environ.get("HERMETIC_LANDRUN_ARGS", "").split()
    for path in read_paths:
        if os.path.exists(path):
            cmd += ["--rox", path]
    cmd += ["--rw", "/dev/null", "--ro", "/dev/urandom", "--rw", priv]
    # Lake passes its whole environment to `lean`. Do the same.
    for name in os.environ:
        cmd += ["--env", name]
    return cmd + ["--"] + command


def redirect_outputs(argv, priv):
    """Point each output flag at the scratch directory.

    Returns the new arguments and the (scratch path, destination) pairs to install.
    The sandbox is the enforcement: an output path that this function does not
    redirect is read-only for `lean`.
    """
    args, outputs = [], []
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg in ("-o", "-i", "-c", "-b") and i + 1 < len(argv):
            dst = argv[i + 1]
            sub = os.path.join(priv, arg[1:])
            os.mkdir(sub)
            base = os.path.basename(dst)
            args += [arg, os.path.join(sub, base)]
            outputs.append((os.path.join(sub, base), dst))
            if arg == "-o" and base.endswith(".olean"):
                # `lean` derives these files from the `-o` path.
                stem, dst_dir = base[: -len(".olean")], os.path.dirname(dst)
                for name in (base + ".server", base + ".private", stem + ".ir", stem + ".ir.sig"):
                    outputs.append((os.path.join(sub, name), os.path.join(dst_dir, name)))
            i += 2
        else:
            args.append(arg)
            i += 1
    return args, outputs


def install(src, dst):
    """Copy one output to its destination.

    The copy has a new inode, so a process that stays alive in the sandbox cannot
    change the installed file through a hard link or an open file descriptor.
    """
    try:
        fd = os.open(src, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    except FileNotFoundError:
        return
    except OSError as e:
        if e.errno != errno.ELOOP:
            raise
        fd = None
    if fd is None or not stat.S_ISREG(os.fstat(fd).st_mode):
        sys.stderr.write(f"hermetic: output is not a regular file: {os.path.basename(src)}\n")
        sys.exit(EXIT_BAD_OUTPUT)
    tmp = os.path.join(os.path.dirname(dst), f".hermetic.{os.getpid()}.{os.path.basename(dst)}")
    with os.fdopen(fd, "rb") as fsrc, open(tmp, "wb") as fdst:
        shutil.copyfileobj(fsrc, fdst, 1 << 20)
    os.replace(tmp, dst)


def main():
    shim_sysroot = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    real_lean = os.path.join(os.path.realpath(os.path.join(shim_sysroot, "real-sysroot")), "bin", "lean")
    landrun = os.path.join(shim_sysroot, "bin", "hermetic-landrun")
    argv = sys.argv[1:]

    # Lake asks `lean` for its sysroot. Answer with the shim sysroot so that Lake
    # keeps using this script as the compiler.
    if argv[:1] == ["--print-prefix"]:
        print(shim_sysroot)
        return 0

    read_paths = [p for p in os.environ.get("HERMETIC_RO_PATHS", "").split(":") if p]
    if not read_paths:
        sys.stderr.write("hermetic: HERMETIC_RO_PATHS is not set\n")
        return EXIT_NO_SANDBOX
    scratch_root = os.environ.get("HERMETIC_SCRATCH") or os.path.join(os.getcwd(), ".lake", "hermetic-scratch")
    os.makedirs(scratch_root, exist_ok=True)
    priv = tempfile.mkdtemp(prefix="m.", dir=scratch_root)
    try:
        args, outputs = redirect_outputs(argv, priv)
        cmd = landrun_command(landrun, read_paths, priv, [real_lean] + args)
        child = os.fork()
        if child == 0:
            try:
                os.execv(cmd[0], cmd)
            except BaseException as e:  # never return into the parent's code
                sys.stderr.write(f"hermetic: cannot start landrun: {e}\n")
                os._exit(EXIT_NO_SANDBOX)
        for sig in (signal.SIGTERM, signal.SIGINT):
            signal.signal(sig, lambda s, _frame: os.kill(child, s))
        while True:
            try:
                _, status = os.waitpid(child, 0)
                break
            except InterruptedError:
                continue
        for src, dst in outputs:
            install(src, dst)
        return os.waitstatus_to_exitcode(status) if os.WIFEXITED(status) else 128 + os.WTERMSIG(status)
    finally:
        shutil.rmtree(priv, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
