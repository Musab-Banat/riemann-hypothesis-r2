#!/usr/bin/env python3
"""Pre-push integrity audit for Musab-Banat/riemann-hypothesis-r2 (runs/riemann/).

Mirrors .github/workflows/riemann-ci.yml to catch manifest drift and axiom issues
before pushing:
  1. Fail-closed MANIFEST.sha256 completeness (0 unlisted, 0 missing) & strict 64-hex format.
  2. Exact SHA-256 digest check for every file in runs/riemann/.
  3. Optional --run-lean builds the 4 layered .olean modules and checks all lean/*.lean
     files on Lean 4.36.0 with strict axiom whitelist {propext, Classical.choice, Quot.sound}.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

DIR = Path(__file__).resolve().parent / "runs" / "riemann"
MANIFEST = DIR / "MANIFEST.sha256"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED_RE = re.compile(r"(sorryAx|ofReduceBool|trustCompiler|native_decide|bv_decide|_native\.)")
AXIOM_LINE_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")

LAYERED = [
    "RiemannSylvester4x4.lean",
    "RiemannIntervalMulBounds.lean",
    "RiemannWeilC8009Cert4x4.lean",
    "RiemannRationalBoxLift.lean",
]


def check_manifest() -> None:
    if not MANIFEST.is_file():
        sys.exit(f"FAIL: missing {MANIFEST}")
    actual = sorted(
        p.relative_to(DIR).as_posix()
        for p in DIR.rglob("*")
        if p.is_file() and "__pycache__" not in p.parts and p.name != "MANIFEST.sha256"
    )
    entries: dict[str, str] = {}
    for idx, ln in enumerate(MANIFEST.read_text(encoding="utf-8").splitlines(), 1):
        m = re.fullmatch(r"([0-9a-f]{64})  ([^ ]+)", ln)
        if not m:
            sys.exit(f"FAIL: malformed line {idx} in MANIFEST.sha256: {ln!r}")
        entries[m.group(2)] = m.group(1)

    unlisted = sorted(set(actual) - set(entries))
    missing = sorted(set(entries) - set(actual))
    if unlisted or missing:
        sys.exit(
            f"FAIL: MANIFEST.sha256 completeness mismatch: "
            f"unlisted={unlisted[:10]}, missing={missing[:10]}"
        )
    for rel in actual:
        got = hashlib.sha256((DIR / rel).read_bytes()).hexdigest()
        if got != entries[rel]:
            sys.exit(f"FAIL: SHA256 mismatch on {rel}")
    print(f"[OK] MANIFEST.sha256: {len(actual)}/{len(actual)} files match strictly (0 unlisted, 0 missing).")


def run_lean_audit(lean_bin: str) -> None:
    lean_files = sorted((DIR / "lean").glob("*.lean"))
    with tempfile.TemporaryDirectory() as td:
        env = os.environ.copy()
        libdir = subprocess.check_output([lean_bin, "--print-libdir"], text=True).strip()
        env["LEAN_PATH"] = f"{td}:{libdir}"
        for mod in LAYERED:
            src = DIR / "lean" / mod
            if src.is_file():
                out_olean = Path(td) / (src.stem + ".olean")
                p = subprocess.run([lean_bin, "-o", str(out_olean), str(src)], env=env, capture_output=True, text=True)
                if p.returncode != 0:
                    sys.exit(f"FAIL: layered build failed on {mod}:\n{p.stdout[-1500:]}\n{p.stderr[-1500:]}")
        ax_total = 0
        for lf in lean_files:
            p = subprocess.run([lean_bin, str(lf)], env=env, capture_output=True, text=True)
            comb = (p.stdout or "") + (p.stderr or "")
            if p.returncode != 0:
                sys.exit(f"FAIL: lean failed on {lf.name}:\n{comb[-2000:]}")
            if BANNED_RE.search(comb):
                sys.exit(f"FAIL: banned construct/axiom in {lf.name}")
            c = 0
            for line in comb.splitlines():
                if "does not depend on any axioms" in line:
                    c += 1
                m = AXIOM_LINE_RE.search(line)
                if m:
                    c += 1
                    bad = {a.strip() for a in m.group(1).split(",") if a.strip()} - ALLOWED
                    if bad:
                        sys.exit(f"FAIL: non-whitelist axioms {sorted(bad)} in {lf.name}: {line}")
            if c == 0:
                sys.exit(f"FAIL: no #print axioms output in {lf.name}")
            ax_total += c
        print(f"[OK] Lean 4.36.0 audit: {len(lean_files)}/{len(lean_files)} PASS ({ax_total} #print axioms).")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--run-lean", action="store_true", help="Compile all lean/*.lean files")
    ap.add_argument("--lean-bin", default="lean", help="Path to Lean 4.36.0 binary")
    args = ap.parse_args()

    check_manifest()
    if args.run_lean:
        run_lean_audit(args.lean_bin)
    print("PRE_PUSH_AUDIT PASS (riemann-hypothesis-r2).")


if __name__ == "__main__":
    main()
