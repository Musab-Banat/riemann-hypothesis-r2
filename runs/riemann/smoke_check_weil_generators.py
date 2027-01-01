#!/usr/bin/env python3
"""
Fast reproducible smoke check for runs/riemann/ Weil certified generators.
Verifies that run_r36_c1_legendre_c16001_certified_weil imports
run_r29_c1_legendre_c1009_certified_weil cleanly (zero ModuleNotFoundError)
and executes a live outward-rounded mpmath.iv Sylvester + LDL^T certification
at c=101, N=4 (dps=60).

Proof Gate: «لم أثبت المسألة»
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_r36_c1_legendre_c16001_certified_weil as r36  # noqa: E402,F401
from run_r29_c1_legendre_c1009_certified_weil import certify_c1_legendre  # noqa: E402


def main() -> int:
    t0 = time.time()
    res = certify_c1_legendre(c_val=101, N_max=7, dims=(4,), dps=60, M=30, K=40)
    n4 = res["certifications"]["N4"]
    assert n4["sylvester_all_positive"] is True, f"Sylvester failed: {n4}"
    assert n4["ldlt_all_positive"] is True, f"LDLT failed: {n4}"
    assert n4["all_midpoints_contained"] is True, f"Midpoint containment failed: {n4}"
    quad_err = float(res["independent_mpquad_max_err_60dps"])
    assert quad_err < 1e-50, f"mp.quad cross-check error too large: {quad_err}"
    dt = time.time() - t0
    print(
        f"SMOKE PASS ({dt:.2f}s): run_r36->run_r29 import OK, "
        f"c=101 N=4 Sylvester+LDLT certified, mp.quad err={quad_err:.3e}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
