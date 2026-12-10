"""Build the reachable Lean sources with the active pinned Mathlib environment.

Run: lake env python /path/to/this/package/verify.py
Use the Lake project for Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def main():
    package = Path(__file__).resolve().parent
    vendor = package / "paperlib-mertens"
    imports = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
    lean = shutil.which("lean")
    if lean is None:
        raise SystemExit("Add the Lean 4.36.0 bin directory to PATH.")
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.36.0," not in version:
        raise SystemExit("Expected Lean 4.36.0. Found " + version.strip())

    with tempfile.TemporaryDirectory(prefix="rough-fifth-lean-") as build:
        env = dict(os.environ)
        paths = [build] + [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join(paths)
        checked = set()

        def compile_module(name):
            if name in checked:
                return
            root = vendor if name.startswith(("TauCeti.", "PaperLib.")) else package
            relative = Path(*name.split(".")).with_suffix(".lean")
            source = root / relative
            if not source.is_file():
                return  # Provided by the Lean toolchain or pinned Mathlib project.
            for dep in imports.findall(source.read_text(encoding="utf-8")):
                compile_module(dep)
            target = (Path(build) / relative).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            options = [] if name.startswith("TauCeti.") else ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
            if name.startswith("PaperLib."):
                options.append("-DmaxSynthPendingDepth=3")
            subprocess.run([lean, *options, "-o", str(target), str(relative)], cwd=root, env=env, check=True)
            checked.add(name)

        parser = argparse.ArgumentParser()
        parser.add_argument("modules", nargs="*", default=["GoldbachTwoProgress", "RoughFifthBlueTwoVisible"])
        for name in parser.parse_args().modules:
            if not (package / Path(*name.split(".")).with_suffix(".lean")).is_file():
                raise SystemExit(f"Unknown local target: {name}")
            compile_module(name)


if __name__ == "__main__":
    main()
