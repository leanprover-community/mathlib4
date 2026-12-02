#!/usr/bin/python3 -I
"""Per-module write confinement for `lean`.

Lake runs this script in place of `lean` (see `make-sysroot.sh`). The script runs the
real `lean` inside a Landlock sandbox. The only writable directory in that sandbox is a
private scratch directory. After `lean` exits, the script copies the module's outputs
from the scratch directory to the paths that Lake asked for.

Result: code that runs while module `M` elaborates can change the outputs of `M` only.

The script calls the Landlock system calls directly. It does not read `/proc`, so it
works inside another Landlock sandbox that hides `/proc`.

Environment (set by the trusted workflow, inherited through Lake):
  HERMETIC_RO_PATHS  colon-separated paths that `lean` can read and execute.
                     Paths that do not exist are ignored.
  HERMETIC_SCRATCH   directory for the private scratch directories.
                     Default: `$PWD/.lake/hermetic-scratch`.
"""

import ctypes
import errno
import os
import shutil
import signal
import stat
import struct
import sys
import tempfile

# Landlock system call numbers. They are the same on x86_64 and aarch64.
SYS_LANDLOCK_CREATE_RULESET = 444
SYS_LANDLOCK_ADD_RULE = 445
SYS_LANDLOCK_RESTRICT_SELF = 446
LANDLOCK_CREATE_RULESET_VERSION = 1
LANDLOCK_RULE_PATH_BENEATH = 1
PR_SET_NO_NEW_PRIVS = 38

FS_EXECUTE = 1 << 0
FS_WRITE_FILE = 1 << 1
FS_READ_FILE = 1 << 2
FS_READ_DIR = 1 << 3
FS_REMOVE_DIR = 1 << 4
FS_REMOVE_FILE = 1 << 5
FS_MAKE_DIR = 1 << 7
FS_MAKE_REG = 1 << 8
FS_MAKE_SYM = 1 << 12
FS_TRUNCATE = 1 << 14  # ABI 3
# Every filesystem right of each ABI version. A handled right is denied unless a rule
# grants it. `FS_REFER` (bit 13, ABI 2) is never granted: it controls a link or rename
# into another directory.
FS_ALL_BY_ABI = {1: (1 << 13) - 1, 2: (1 << 14) - 1, 3: (1 << 15) - 1, 5: (1 << 16) - 1}
NET_TCP_ALL = 0b11  # bind and connect, ABI 4
SCOPE_ALL = 0b11  # abstract UNIX sockets and signals, ABI 6

FS_READ = FS_READ_FILE | FS_READ_DIR | FS_EXECUTE
FS_WRITE_DIR = (
    FS_READ_FILE | FS_READ_DIR | FS_WRITE_FILE | FS_TRUNCATE
    | FS_REMOVE_DIR | FS_REMOVE_FILE | FS_MAKE_DIR | FS_MAKE_REG | FS_MAKE_SYM
)
FS_FILE_RIGHTS = FS_EXECUTE | FS_WRITE_FILE | FS_READ_FILE | FS_TRUNCATE

EXIT_BAD_OUTPUT = 97
EXIT_NO_SANDBOX = 98

libc = ctypes.CDLL(None, use_errno=True)
libc.syscall.restype = ctypes.c_long


def syscall(*args):
    result = libc.syscall(*args)
    if result < 0:
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err))
    return result


def confine(read_paths, write_dir):
    """Restrict this process: read `read_paths`, write `write_dir`, nothing else."""
    abi = syscall(SYS_LANDLOCK_CREATE_RULESET, None, ctypes.c_size_t(0),
                  LANDLOCK_CREATE_RULESET_VERSION)
    handled_fs = FS_ALL_BY_ABI[max(v for v in FS_ALL_BY_ABI if v <= abi)]
    fields = [handled_fs]
    if abi >= 4:
        fields.append(NET_TCP_ALL)
    if abi >= 6:
        fields.append(SCOPE_ALL)
    attr = struct.pack(f"{len(fields)}Q", *fields)
    ruleset = syscall(SYS_LANDLOCK_CREATE_RULESET, attr, ctypes.c_size_t(len(attr)), 0)

    def allow(path, rights):
        try:
            fd = os.open(path, os.O_PATH | os.O_CLOEXEC)
        except FileNotFoundError:
            return
        if not stat.S_ISDIR(os.fstat(fd).st_mode):
            rights &= FS_FILE_RIGHTS
        rule = struct.pack("=Qi", rights & handled_fs, fd)
        syscall(SYS_LANDLOCK_ADD_RULE, ruleset, LANDLOCK_RULE_PATH_BENEATH, rule, 0)
        os.close(fd)

    for path in read_paths:
        allow(path, FS_READ)
    allow("/dev/null", FS_READ_FILE | FS_WRITE_FILE)
    allow("/dev/urandom", FS_READ_FILE)
    allow(write_dir, FS_WRITE_DIR)
    if libc.prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0:
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err))
    syscall(SYS_LANDLOCK_RESTRICT_SELF, ruleset, 0)
    os.close(ruleset)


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
        child = os.fork()
        if child == 0:
            try:
                confine(read_paths, priv)
                os.execv(real_lean, [real_lean] + args)
            except BaseException as e:  # never return into the parent's code
                sys.stderr.write(f"hermetic: cannot start the sandbox: {e}\n")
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
