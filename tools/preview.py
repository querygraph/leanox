"""Build the preview from a fresh source archive and test the unpacked binary."""
import gzip
import hashlib
import io
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tarfile
import tempfile


def require(cond, message):
    if not cond:
        sys.exit(message)


def archive(out, stem, files):
    dest = out / (stem + ".tar.gz")
    with dest.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
        with tarfile.open(mode="w|", fileobj=gz) as tar:
            for name, src in sorted(files.items()):
                require(not src.is_symlink() and src.is_file(), f"Invalid file {src}")
                item = tarfile.TarInfo(f"{stem}/{name}")
                item.mode = 0o755 if name == "bin/leanox" or src.suffix == ".sh" else 0o644
                data = src.read_bytes()
                item.size = len(data)
                tar.addfile(item, io.BytesIO(data))
    return dest


def source_files():
    top = ("LICENSE NOTICE PREVIEW.md README.md Why-LeanOx.md ARCHITECTURE.md BENCHMARKS.md VERSION "
           "Makefile dune-project lean-toolchain .gitignore")
    files = {name: Path(name) for name in top.split()}
    extensions = {".ml", ".mli", ".mll", ".sh", ".py", ".lean", ".ndjson", ".binders",
                  ".c", ".h", ".cpp", ".hpp", ".olean", ".gz", ".jsonl"}
    for directory in "bin lib examples proofs tools runtime test bridge".split():
        for p in Path(directory).rglob("*"):
            if p.name in ("dune", "instances.txt", "frontend.txt", "LICENSE") or p.suffix in extensions:
                files[str(p)] = p
    return files


def smoke(root, version, jobs):
    binary = root / "bin/leanox"
    # No elan, opam, or dependency on the compiler used for the build.
    isolated = {"PATH": "/usr/bin:/bin", "HOME": str(root), "LEANOX_MAX_DOMAINS": str(jobs)}

    def check(*args, code=0, env=isolated, expected=""):
        result = subprocess.run([binary, *args], text=True, capture_output=True, cwd=root, env=env)
        require(result.returncode == code and expected in result.stdout + result.stderr,
                f"Failed {args}\n{result.stdout}\n{result.stderr}")
        return result.stdout

    check("--version", expected="leanox " + version)
    for j in ("1", str(jobs)):
        check("check", "--no-axioms", "-j", j, "test/data/demo.ndjson",
              expected="96 declarations, 0 errors, 0 axioms")
        check("check", "-j", j, "test/data/altered-add.ndjson", code=1,
              expected="primitive dependency Nat.add differs")
    check("native", "--no-axioms", "examples/Patterns.lean")
    check("eval", "--native", "examples/Native.lean", "sumSquares", "7", "24", expected="625\n")
    check("check", "-j", "36", "test/data/demo.ndjson", expected=f"max domains {jobs}\n")
    a, b = [check("export", "-j", j, "examples/Patterns.lean") for j in ("1", str(jobs))]
    require(a == b, "Different exports across domain counts")
    (root / "roundtrip.ndjson").write_text(a)
    check("check", "--no-axioms", "roundtrip.ndjson")
    check("compile", "--native", "--oracle", "-o", "sums", "examples/Loops.lean",
          "Loops.stride", env=os.environ)
    require(subprocess.check_output([root / "sums", "12"], text=True, env=isolated) == "26\n",
            "Incorrect compiled result")
    print("Unpacked preview passed positive, negative, export, domain and compilation checks.")


# By system: its name in the archive's, and the libraries that the binary
# may load. GMP is the only one a user may have to install.
SYSTEMS = {
    "Darwin": ("macos", r"/usr/lib/.*|/System/Library/.*"
                        r"|(/opt/homebrew|/usr/local)/opt/gmp/lib/libgmp\.10\.dylib"),
    "Linux": ("linux", r"linux-vdso\.so\.1|/lib64/ld-linux-x86-64\.so\.2|/lib/ld-linux-aarch64\.so\.1"
                       r"|lib(c|m)\.so\.6|lib(dl|pthread)\.so\.2|libgcc_s\.so\.1|libgmp\.so\.10"),
}


def dependencies(binary):
    """What the loader will look for, by path on macOS and by name on Linux."""
    mac = platform.system() == "Darwin"
    out = subprocess.check_output(["otool", "-L", binary] if mac else ["ldd", binary], text=True)
    return [line.split()[0] for line in out.splitlines()[1 if mac else 0:]]


def main():
    jobs = int(sys.argv[1])
    require(1 <= jobs <= 36, "Choose 1 to 36 jobs")
    require(platform.system() in SYSTEMS, "Binary previews are for macOS and Linux")
    system, allowed = SYSTEMS[platform.system()]
    version = Path("VERSION").read_text().strip()
    stem = f"leanox-{version}"
    target = f"{stem}-{system}-{platform.machine()}"
    out = Path("_build/preview").resolve()
    out.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=out) as folder:
        stage = Path(folder)
        source = archive(stage, stem, source_files())
        subprocess.run(["tar", "-xzf", source], cwd=stage, check=True)
        tree = stage / stem
        subprocess.run(["dune", "build", "--root", ".", "-j", str(jobs), "--profile", "release", "bin/main.exe"],
                       cwd=tree, check=True, env=dict(os.environ, LEANOX_PORTABLE="1",
                                                     LEANOX_MAX_DOMAINS="1"))
        # Strip the linker's object-file paths from a private copy.
        binary = stage / "leanox"
        binary.write_bytes((tree / "_build/default/bin/main.exe").read_bytes())
        binary.chmod(0o755)
        subprocess.run(["strip", "-S", binary], check=True)
        if system == "macos":
            # An ad hoc signature is for Mach-O integrity, not provenance.
            subprocess.run(["codesign", "--force", "--sign", "-", "--timestamp=none",
                            "--identifier", "leanox", binary], check=True)
            subprocess.run(["codesign", "--verify", binary], check=True)
        require(os.fsencode(Path.home()) + b"/" not in binary.read_bytes(), "Embedded home directory")
        for path in dependencies(binary):
            require(re.fullmatch(allowed, path), f"Unexpected dependency {path}")
        files = {name: tree / name for name in
                 ("LICENSE", "NOTICE", "lib/cadical/LICENSE", "PREVIEW.md", "VERSION", "lean-toolchain",
                  "examples/Native.lean", "examples/Patterns.lean", "examples/Loops.lean",
                  "test/data/demo.ndjson", "test/data/altered-add.ndjson")}
        files["bin/leanox"] = binary
        package = archive(stage, target, files)
        subprocess.run(["tar", "-xzf", package], cwd=stage, check=True)
        smoke(stage / target, version, jobs)
        sums = stage / f"{target}.sha256"
        sums.write_text("".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n"
                                for p in (source, package)))
        for path in (source, package, sums):
            path.replace(out / path.name)
            print(out / path.name)


if __name__ == "__main__":
    main()
