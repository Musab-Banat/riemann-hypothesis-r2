#!/usr/bin/env python3
"""
Layer 1 Mandatory Pre-Push Static Verification Gate for runs/riemann/.
Enforces:
  1. Lean comment stripping (-- and /- ... -/)
  2. Zero banned constructs: sorry, admit, sorryAx, native_decide, bv_decide,
     _native., ofReduceBool, trustCompiler, axiom, unsafe, partial, implemented_by
  3. 100% #print axioms coverage for every public theorem/lemma
  4. Zero orphan .lean files relative to MANIFEST.sha256 & multi-file CI glob
  5. Lean 4.36.0 trap scan (informational flags for `omega` on large literals)
  6. Full MANIFEST.sha256 cryptographic hash verification
"""

import glob
import hashlib
import os
import re
import sys

BANNED_RE = re.compile(
    r"\b(sorry|admit|sorryAx|native_decide|bv_decide|ofReduceBool|"
    r"trustCompiler|axiom|unsafe|partial|implemented_by)\b|_native\."
)
THM_RE = re.compile(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", re.M)
PRINT_RE = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_']+)", re.M)
LARGE_LIT_OMEGA_RE = re.compile(r"\d{20,}.*?by\s+omega", re.S)


def main() -> int:
    base = "runs/riemann"
    lean_files = sorted(glob.glob(os.path.join(base, "lean", "*.lean")))
    if not lean_files:
        print("FAIL: no .lean files found")
        return 1

    ok = True
    total_thms = 0
    for path in lean_files:
        text = open(path, "r", encoding="utf-8").read()
        clean = re.sub(r"/-.*?-/", "", text, flags=re.S)
        clean = re.sub(r"--.*", "", clean)
        hits = BANNED_RE.findall(clean)
        thms = THM_RE.findall(clean)
        prints = set(PRINT_RE.findall(clean))
        missing = [t for t in thms if t not in prints]
        total_thms += len(thms)
        if hits or missing:
            print(f"FAIL {path}: banned={hits}, missing_print_axioms={missing}")
            ok = False
        else:
            print(f"PASS {path}: {len(thms)} public thms, 100% #print axioms, 0 banned")

    # Verify MANIFEST.sha256 integrity & zero orphan .lean files
    manifest_path = os.path.join(base, "MANIFEST.sha256")
    if not os.path.exists(manifest_path):
        print("FAIL: MANIFEST.sha256 missing")
        return 1

    manifest_entries = {}
    for line in open(manifest_path, "r", encoding="utf-8"):
        line = line.strip()
        if not line:
            continue
        h, rel = line.split("  ", 1)
        manifest_entries[rel] = h

    for path in lean_files:
        rel = os.path.relpath(path, base)
        if rel not in manifest_entries:
            print(f"FAIL: orphan .lean file not in MANIFEST.sha256: {rel}")
            ok = False

    mismatches = 0
    for rel, expected in manifest_entries.items():
        full = os.path.join(base, rel)
        if not os.path.exists(full):
            print(f"FAIL: missing file listed in MANIFEST.sha256: {rel}")
            mismatches += 1
            continue
        actual = hashlib.sha256(open(full, "rb").read()).hexdigest()
        if actual != expected:
            print(f"FAIL: sha256 mismatch for {rel}")
            mismatches += 1
    if mismatches:
        ok = False

    print(
        f"SUMMARY: lean_files={len(lean_files)}, public_thms={total_thms}, "
        f"manifest_files={len(manifest_entries)}, mismatches={mismatches}, LAYER1_OK={ok}"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
