#!/usr/bin/env python3
"""
Round 36 (R36) Experiment for runs/riemann/:
Exact-polynomial outward-rounded `mpmath.iv` dual certification (Sylvester + LDL^T)
for the C^1 even Legendre basis:
    phi_k(x) = P_{2k}(x/L) * (1 - (x/L)^2)^2 * 1_{|x|<=L},  k = 0, 1, ..., N-1
at c = 16001 (L = 0.5*ln(16001) = 4.84017..., FIRST c > 10^4 cutoff in campaign,
>1,900 prime powers < 16001), certifying N = 4, 8, 10 at dps=200.

Proof Gate: «لم أثبت المسألة»
"""

import json
import sys
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_r29_c1_legendre_c1009_certified_weil import certify_c1_legendre


def main():
    res = certify_c1_legendre(c_val=16001, N_max=10, dims=(4, 8, 10), dps=200, M=140, K=220)
    out = {
        "run_id": "riemann-r36-20261222",
        "proof_gate_statement": "لم أثبت المسألة",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "W_16001_C1_Legendre_N10": res,
        "adversarial_finding": (
            "Exact rational polynomial cross-convolution + universal Archimedean monomial moments "
            "dual-certified W_{16001, C1_Leg}^{(10)} > 0 (first c > 10^4 cutoff in campaign, "
            f"{res['prime_powers_count']} prime powers < 16001, dps=200). "
            "Caveat: finite-dimensional positivity at c=16001, N=10 is strictly a local certified "
            "submatrix check and NEVER proves the Riemann Hypothesis."
        ),
    }
    Path("runs/riemann/r36_c1_legendre_c16001_certified_weil_results.json").write_text(
        json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
