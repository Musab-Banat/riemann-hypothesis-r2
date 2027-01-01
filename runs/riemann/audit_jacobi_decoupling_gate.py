#!/usr/bin/env python3
"""
Strict Red-Team Gate (2027-01-01) for Weil-Gram / Jacobi audits in runs/riemann/:
Enforces:
  1. J/raw <= 10.0 across ALL step pairs (rejects Jacobi/raw decoupling such as R230 186.50x).
  2. rel_drift <= 0.05 (5.0%) across ALL steps (both pre-step and final step, raw and Jacobi).
  3. Hard policy floor: bal12 cutoff/d >= 1.80x and bal10 cutoff/d >= 1.40x.

Proof Gate: «لم أثبت المسألة»
"""

import argparse
import glob
import json
import sys
from pathlib import Path

STEP_PAIRS = [
    ("raw_rel_drift_4800k_to_7200k", "jacobi_rel_drift_4800k_to_7200k", "4.8M->7.2M"),
    ("raw_rel_drift_7200k_to_9600k", "jacobi_rel_drift_7200k_to_9600k", "7.2M->9.6M"),
    ("raw_rel_drift_9600k_to_12000k", "jacobi_rel_drift_9600k_to_12000k", "9.6M->12.0M"),
]


def audit_file(path: Path, max_jraw: float = 10.0, max_drift: float = 0.05) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    rnd = data.get("round", path.stem)
    violations = []
    tracks_checked = 0
    for key, val in data.items():
        if not isinstance(val, dict) or "tiles" not in val:
            continue
        tracks_checked += 1
        dim = val.get("dim")
        ratio = val.get("cutoff_over_d_ratio")
        if dim == 12 and isinstance(ratio, (int, float)) and ratio < 1.80:
            violations.append(f"{rnd}:{key} HALT_RATIO bal12={ratio:.3f}x < 1.80x")
        if dim == 10 and isinstance(ratio, (int, float)) and ratio < 1.40:
            violations.append(f"{rnd}:{key} HALT_RATIO bal10={ratio:.3f}x < 1.40x")
        for tile in val["tiles"]:
            t0 = tile.get("t0")
            for dk, dv in tile.items():
                if "rel_drift" in dk and isinstance(dv, (int, float)) and dv > max_drift:
                    violations.append(f"{rnd}:{key}:t0={t0} DRIFT>5% {dk}={dv:.5f}")
            for sr, sj, label in STEP_PAIRS:
                rv, jv = tile.get(sr), tile.get(sj)
                if isinstance(rv, (int, float)) and isinstance(jv, (int, float)) and rv > 0:
                    jr = jv / rv
                    if jr > max_jraw:
                        violations.append(
                            f"{rnd}:{key}:t0={t0} J/RAW>10x [{label}] J/raw={jr:.2f}x ({jv:.5f}/{rv:.5f})"
                        )
    return {
        "file": path.name,
        "round": rnd,
        "tracks_checked": tracks_checked,
        "pass": len(violations) == 0,
        "violations": violations,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*", help="JSON files to audit (default: runs/riemann/r2[3-6][0-9]*_audit.json)")
    ap.add_argument("--strict-exit", action="store_true", help="Exit 1 if any violation is found")
    args = ap.parse_args()
    paths = [Path(f) for f in args.files] if args.files else sorted(
        Path(p) for p in glob.glob(str(Path(__file__).resolve().parent / "r2[3-6][0-9]*_audit.json"))
    )
    total_v = 0
    failed_files = 0
    for p in paths:
        res = audit_file(p)
        if not res["pass"]:
            failed_files += 1
            total_v += len(res["violations"])
    print(
        f"STRICT RED-TEAM GATE SUMMARY: audited={len(paths)} files, "
        f"failed_files={failed_files}, total_violations={total_v}"
    )
    if args.strict_exit and total_v > 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
