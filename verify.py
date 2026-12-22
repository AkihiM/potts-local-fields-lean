"""Source-only verification in a fresh disposable directory. Python 3.10+, elan, Git."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ENV = os.environ.copy()
ENV.setdefault("LEAN_NUM_THREADS", "4")
ENV["GIT_TERMINAL_PROMPT"] = "0"

def run(*args, cwd, capture=False):
    return subprocess.run(args, cwd=cwd, env=ENV, check=True,
                          stdout=subprocess.PIPE if capture else None,
                          encoding="utf-8" if capture else None).stdout


def check_package(path, pkg):
    head = run("git", "rev-parse", "HEAD", cwd=path, capture=True).strip()
    if head != pkg["rev"]:
        raise RuntimeError(f"Wrong commit in {path}: {head}")
    dirty = run("git", "status", "--porcelain", "--untracked-files=no", cwd=path, capture=True)
    if dirty:
        raise RuntimeError(f"Modified tracked files in {path}: {dirty}")
    print(pkg["name"], head, flush=True)


def fetch(dest, pkg):
    path = dest / ".lake/packages" / pkg["name"]
    path.mkdir(parents=True, exist_ok=True)
    if not (path / ".git").is_dir():
        run("git", "init", "-q", cwd=path)
        run("git", "config", "core.autocrlf", "false", cwd=path)
        run("git", "remote", "add", "origin", pkg["url"], cwd=path)
    for n in range(3):
        try:
            run("git", "fetch", "-q", "--depth=1", "origin", pkg["rev"], cwd=path)
            break
        except subprocess.CalledProcessError:
            if n == 2:
                raise
            time.sleep(3)
    run("git", "checkout", "-q", "--detach", pkg["rev"], cwd=path)
    check_package(path, pkg)


def prepare(dest, packages, imports, local=None):
    if local is None:
        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(lambda p: fetch(dest, p), packages))
        run("lake", "exe", "cache", "get", *sorted(imports), cwd=dest)
    else:
        for pkg in packages:
            check_package(local / pkg["name"], pkg)
        (dest / ".lake").mkdir(exist_ok=True)
        link = dest / ".lake/packages"
        if os.name == "nt":
            run("powershell", "-NoProfile", "-NonInteractive", "-Command",
                "New-Item -ItemType Junction -Path '.lake/packages' -Target $env:POTTS_LOCKED",
                cwd=dest)
        else:
            link.symlink_to(local, target_is_directory=True)

NAMES = set("""
PottsFields.theorem_1_1
PottsFields.theorem_1_1_equality
PottsFields.regular_corollary
PottsFields.lemma_2_1
PottsFields.lemma_3_1
PottsFields.theorem_4_1
PottsFields.theorem_4_1_equality
PottsFields.theorem_5_1
PottsFields.theorem_5_1_spectral
PottsFields.proposition_5_2
PottsFields.proposition_5_2_regular
PottsFields.theorem_5_3
PottsFields.theorem_5_3_unrestricted
PottsFields.PottsLocalFields.triangle_free_bound
PottsFields.PottsLocalFields.Stability.potts_polynomial
PottsFields.PottsLocalFields.Stability.proper_count
PottsFields.PottsLocalFields.Stability.regular_log
PottsFields.PottsLocalFields.nonpositive_on_zero_sum
PottsFields.PottsLocalFields.Zst_eq_double_sum
PottsFields.PottsLocalFields.Zst_eq_partFunP_Kdd
PottsFields.PottsLocalFields.boundB_regular
PottsFields.PottsLocalFields.pairCondition_of_triangle
PottsFields.PottsLocalFields.bound_of_pairCondition
PottsFields.PottsLocalFields.pairCondition_of_spectrum
PottsFields.PottsLocalFields.crossed_bound
PottsFields.PottsLocalFields.Expansion.violation
PottsFields.PottsLocalFields.Four.counterexample
PottsFields.PottsLocalFields.Five.counterexample
PottsFields.PottsLocalFields.identity_triangle_violation
PottsFields.PottsLocalFields.Stability.triangle_control
PottsFields.PottsLocalFields.Stability.no_uniform_on_Ico
""".split())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(report):
    actual = set()
    for name, details in re.findall(
            r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]$", report, re.M):
        if name in actual or set(re.split(r",\s*", details)) != ALLOWED:
            raise RuntimeError(f"Duplicate or unexpected axiom list for {name}: {details}")
        actual.add(name)
    if actual != NAMES:
        raise RuntimeError(f"Unexpected or missing results: {actual ^ NAMES}")


def sources(dest):
    for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json", "PottsFields.lean", "Audit.lean"):
        shutil.copyfile(ROOT / name, dest / name)
    (dest / "PottsFields").mkdir()
    for f in (ROOT / "PottsFields").glob("*.lean"):
        shutil.copyfile(f, dest / "PottsFields" / f.name)
    files = [dest / "Audit.lean", dest / "PottsFields.lean", *sorted((dest / "PottsFields").glob("*.lean"))]
    imports = set()
    lines = 0
    for f in files:
        src = f.read_text(encoding="utf-8")
        lines += len(src.splitlines())
        hit = re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool|ofReduceNat|implemented_by|extern|allowUnsafeReducibility)\b", src)
        if hit:
            raise RuntimeError(f"Unexpected token {hit[0]!r} in {f}")
        imports.update(re.findall(r"^(?:public )?import (Mathlib\.[\w.]+)", src, re.M))
    print(f"Lean sources: {len(files)} files, {lines} lines", flush=True)
    return imports


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packages", type=Path, help="Reuse an existing locked .lake/packages tree.")
    ap.add_argument("--replay", action="store_true", help="Also replay the library with leanchecker --fresh.")
    ap.add_argument("--parent", type=Path, help="Parent directory for a new temporary checkout.")
    args = ap.parse_args()
    start = time.monotonic()
    dest = Path(tempfile.mkdtemp(prefix="potts-p1-", dir=args.parent)).resolve()
    print("Fresh project:", dest, flush=True)
    imports = sources(dest)
    run("lean", "--version", cwd=dest)
    run("lake", "--version", cwd=dest)
    packages = json.loads((dest / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    local = args.packages.resolve(strict=True) if args.packages else None
    if local:
        ENV["POTTS_LOCKED"] = str(local)
    prepare(dest, packages, imports, local)
    ready = time.monotonic()
    print(f"Setup: {ready - start:.2f} s", flush=True)
    run("lake", "build", cwd=dest)
    built = time.monotonic()
    print(f"Build: {built - ready:.2f} s", flush=True)
    report = run("lake", "env", "lean", "Audit.lean", cwd=dest, capture=True)
    print(report, flush=True)
    (dest / "audit.txt").write_text(report, encoding="utf-8")
    audit(report)
    audited = time.monotonic()
    print(f"Axiom checks: {len(NAMES)} passed in {audited - built:.2f} s", flush=True)
    if args.replay:
        run("lake", "env", "leanchecker", "-v", "--fresh", "PottsFields", cwd=dest)
        print(f"Kernel replay: {time.monotonic() - audited:.2f} s", flush=True)
    for name in ("lake-manifest.json", "lean-toolchain", "lakefile.toml"):
        if (ROOT / name).read_bytes() != (dest / name).read_bytes():
            raise RuntimeError(f"Changed lock or configuration: {name}")
    print(f"PASS ({time.monotonic() - start:.2f} s). Build directory retained at {dest}", flush=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()

