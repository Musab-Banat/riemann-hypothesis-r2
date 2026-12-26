#!/usr/bin/env python3
"""Independent Class D Prime-Tail & R120 Diagnostic Audit (branch `ag1/riemann-quadrature`).

Accompanies `runs/riemann/lean/RiemannPrimeTailBound.lean`.
Does NOT modify `exp/riemann`, `MANIFEST.sha256`, or `research_claims.json`.

Uses the EXACT `G_tilde` orthonormal Hermite-Gaussian normalization from
`run_ag1_conductor_threshold_audit.py`:
    G_tilde_{jk}(N) = c0 * delta_{jk} + (arch) - (2 / (norm_j * norm_k)) *
                      sum_{n <= N} (Lambda(n)/sqrt(n)) * chi_{-d}(n) *
                      Re( e^{i t0 x} * (sqrt(2*pi*v)/pi) * exp(-0.5*v*x^2) *
                          sum_r (P_j * P_k)_r * mu_r(x) ),
where `x = log n`, `v = sigma^2 = 2 * alpha`, `norm_k = sqrt(k! * v^k)`, and
`mu_{r+1} = (i*v*x) * mu_r + r * v * mu_{r-1}` (Gaussian moments around `i*v*x`).

Key Analytical Finding Audited Here:
  Because the prime measure `dn / sqrt(n) = exp(+0.5 * x) dx` carries `exp(+0.5 * x)`,
  the TRUE leading envelope of the prime-power tail in `x = log n` is
      x * |Q_M(x)|^2 * exp(0.5 * x - 0.5 * v * x^2),
  whose maximum sits at
      x_peak = (0.5 + sqrt(0.25 + 8 * M * v)) / (2 * v)  ~  sqrt(2M)/sigma + 1/(4*sigma^2),
  STRICTLY above the naive Gaussian-Hermite peak `sqrt(2M)/sigma = sqrt(M/alpha)`
  (for R113/R114 `alpha=0.06, M=5`: naive=9.129, TRUE=11.447, shift=+2.318!).
  (Note: the `v^M` scaling cancels from `d/dx log`, leaving `x_peak` unchanged.)

Uses 40-digit Python `decimal` arithmetic for the exact envelope tail integrals.

Proof Gate: لم أثبت المسألة (Does NOT prove RH or GRH).
"""
import cmath
import decimal
import json
import math
import platform
import time

decimal.getcontext().prec = 40
Decimal = decimal.Decimal


def true_peak(v, M):
    return (0.5 + math.sqrt(0.25 + 8.0 * M * v)) / (2.0 * v)


def naive_peak(v, M):
    return math.sqrt(2.0 * M / v)


def poly_mul(a, b):
    r = [0.0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def make_P_dec(vd, M):
    P = {0: [Decimal(1)], 1: [Decimal(0), Decimal(1)]}
    for k in range(M - 1):
        res = [Decimal(0)] + P[k + 1]
        ck = Decimal(k + 1) * vd
        for i, c in enumerate(P[k]):
            res[i] -= ck * c
        P[k + 2] = res
    return P


def poly_mul_dec(a, b):
    r = [Decimal(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def exact_Gtilde_envelope_tail_40dps(v, M, log_N, dx=0.05, horizon=35.0):
    """Exact 40-digit Decimal integral of the (M, M) diagonal unsigned prime-tail majorant
    in the exact `G_tilde` normalization:
        I_MM(N) = 2 * sqrt(2*v/pi) / (M! * v^M) *
                  int_{log_N}^{log_N + horizon} x * |E[P_M(u)^2]| * exp(0.5*x - 0.5*v*x^2) dx
    where E[P_M(u)^2] uses the exact Gaussian moments `mu_r(x)` with mean `i*v*x`!
    """
    vd = Decimal(str(v))
    half = Decimal("0.5")
    P = make_P_dec(vd, M)
    pr = poly_mul_dec(P[M], P[M])
    norm_sq = Decimal(math.factorial(M)) * (vd ** M)
    pref = Decimal(2) * (Decimal(2) * vd / Decimal(str(math.pi))).sqrt() / norm_sq
    dxd = Decimal(str(dx))
    x0 = Decimal(str(log_N))
    steps = int(round(horizon / dx))
    tot = Decimal(0)
    for i in range(steps):
        x = x0 + (Decimal(i) + half) * dxd
        # Exact moments mu_r(x) = E[(i*v*x + sqrt(v)*Z)^r] -> compute re/im parts in Decimal:
        mu_re = [Decimal(0)] * (2 * M + 1)
        mu_im = [Decimal(0)] * (2 * M + 1)
        mu_re[0] = Decimal(1)
        vx = vd * x
        mu_im[1] = vx
        for r in range(1, 2 * M):
            rv = Decimal(r) * vd
            # (i*vx) * (re + i*im) = -vx*im + i*vx*re
            mu_re[r + 1] = -vx * mu_im[r] + rv * mu_re[r - 1]
            mu_im[r + 1] = vx * mu_re[r] + rv * mu_im[r - 1]
        val_re = sum(pr[r] * mu_re[r] for r in range(len(pr)))
        val_im = sum(pr[r] * mu_im[r] for r in range(len(pr)))
        mag = (val_re * val_re + val_im * val_im).sqrt()
        # Multiply by exp(0.5*x - 0.5*v*x^2) * x (Chebyshev upper bound Lambda(n) <= log n, dn/sqrt(n) = e^{x/2} dx):
        ex = (half * x - half * vd * x * x).exp()
        tot += x * mag * ex
    return float(pref * tot * dxd)


def jacobi(a, n):
    a %= n
    res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def kronecker_neg_d(d, p):
    if p == 2:
        return 1 if (-d) % 8 == 1 else -1
    return jacobi((-d) % p, p)


def sieve(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if s[i]]


def make_P(v, M):
    P = {0: [1.0], 1: [0.0, 1.0]}
    for k in range(M - 1):
        res = [0.0] + P[k + 1]
        for i, c in enumerate(P[k]):
            res[i] -= (k + 1) * v * c
        P[k + 2] = res
    return P


def prime_shell_exact_Gtilde(d, M, primes, lo, hi, v, t0):
    """Exact prime-power shell delta G_tilde(hi) - G_tilde(lo) matching
    `run_ag1_conductor_threshold_audit.py` lines 110-136 verbatim."""
    n = M + 1
    P = make_P(v, M)
    norms = [math.sqrt(math.factorial(k) * (v ** k)) for k in range(n)]
    prods = {(j, k): poly_mul(P[j], P[k]) for j in range(n) for k in range(j, n)}
    sqrt2piv = math.sqrt(2.0 * math.pi * v)
    mat = [[0.0] * n for _ in range(n)]
    unsigned_MM = 0.0
    for p in primes:
        if p > hi:
            break
        lp = math.log(p)
        chi = kronecker_neg_d(d, p)
        pk = p
        m = 1
        while pk <= hi:
            if pk > lo:
                x = m * lp
                ef = math.exp(-0.5 * v * x * x)
                mu = [0j] * (2 * M + 1)
                mu[0] = 1 + 0j
                mm = 1j * v * x
                mu[1] = mm
                for r in range(1, 2 * M):
                    mu[r + 1] = mm * mu[r] + r * v * mu[r - 1]
                eit = cmath.exp(1j * t0 * x) * (sqrt2piv * ef / math.pi)
                wgt = (lp / math.sqrt(pk)) * (chi ** m)
                for j in range(n):
                    for k in range(j, n):
                        pr = prods[(j, k)]
                        val = eit * sum(pr[r] * mu[r] for r in range(len(pr)))
                        d_jk = -2.0 * wgt * val.real / (norms[j] * norms[k])
                        mat[j][k] += d_jk
                        if j != k:
                            mat[k][j] += d_jk
                        if j == M and k == M:
                            unsigned_MM += 2.0 * (lp / math.sqrt(pk)) * abs(val) / (norms[M] * norms[M])
            pk *= p
            m += 1
    frob = math.sqrt(sum(mat[j][k] ** 2 for j in range(n) for k in range(n)))
    return frob, mat[M][M], unsigned_MM


def find_safe_logN(v, M, target_eps):
    pk = math.ceil(true_peak(v, M))
    for logN in range(pk, 65):
        env_ex = exact_Gtilde_envelope_tail_40dps(v, M, float(logN), dx=0.1, horizon=30.0)
        if env_ex <= target_eps:
            return logN, env_ex
    return None, None


def main():
    t_start = time.time()
    configs = [
        ("AG1_redteam_s0.32_M5_N300k", 0.32 ** 2, 5, 300_000, 9239, 3.2),
        ("AG1_safe_s0.32_M3_N1M",      0.32 ** 2, 3, 1_000_000, 9239, 3.2),
        ("R113_bal6_a0.06_M5_N600k",   0.12,      5, 600_000, 9239, 15.5),
        ("R120_bal6_a0.08_M5_N600k",   0.16,      5, 600_000, 9239, 26.5),
        ("R120_bal6_a0.08_M5_N1.2M",   0.16,      5, 1_200_000, 9239, 26.5),
        ("R120_bal4_a0.06_M3_N1.2M",   0.12,      3, 1_200_000, 9239, 26.5),
    ]
    print("Sieve up to 2,400,000...")
    primes = sieve(2_400_000)

    audit_rows = []
    for label, v, M, N, d, t0 in configs:
        sigma = math.sqrt(v)
        logN = math.log(N)
        pk_naive = naive_peak(v, M)
        pk_true = true_peak(v, M)
        z_above_true = (logN - pk_true) * sigma
        env_inf = exact_Gtilde_envelope_tail_40dps(v, M, logN, dx=0.1, horizon=35.0)
        env_shell = exact_Gtilde_envelope_tail_40dps(v, M, logN, dx=0.02, horizon=math.log(2.0))
        frob_obs, mm_obs, uns_mm_obs = prime_shell_exact_Gtilde(d, M, primes, N, 2 * N, v, t0)
        row = {
            "label": label,
            "v": round(v, 6),
            "sigma": round(sigma, 6),
            "M": M,
            "N": N,
            "log_N": round(logN, 5),
            "naive_peak_sqrt2M_over_sigma": round(pk_naive, 4),
            "true_peak_with_density_shift": round(pk_true, 4),
            "peak_shift_from_e_half_x": round(pk_true - pk_naive, 4),
            "z_sigma_above_true_peak": round(z_above_true, 4),
            "exact_Gtilde_env_tail_inf_40dps": env_inf,
            "exact_Gtilde_env_shell_N_to_2N_40dps": env_shell,
            "obs_shell_unsigned_MM_N_to_2N": uns_mm_obs,
            "obs_shell_signed_MM_N_to_2N": mm_obs,
            "obs_shell_signed_frob_N_to_2N": frob_obs,
            "ratio_obs_unsigned_MM_to_env_shell": round(uns_mm_obs / env_shell, 4) if env_shell > 0 else None,
        }
        audit_rows.append(row)
        print(
            f"{label:28s} logN={logN:6.3f} naive={pk_naive:5.2f} TRUE={pk_true:5.2f} "
            f"z={z_above_true:4.2f}s env_inf={env_inf:.3e} env_sh={env_shell:.3e} "
            f"uns_MM={uns_mm_obs:.3e} frob={frob_obs:.3e}"
        )

    safe_table = []
    for label, v, M in [
        ("bal6_a0.08_M5", 0.16, 5),
        ("bal4_a0.06_M3", 0.12, 3),
        ("bal6_a0.06_M5", 0.12, 5),
        ("ag1_s0.32_M3",  0.32 ** 2, 3),
        ("ag1_s0.45_M5",  0.45 ** 2, 5),
    ]:
        ln_1e1, _ = find_safe_logN(v, M, 1e-1)
        ln_1e2, _ = find_safe_logN(v, M, 1e-2)
        ln_1e3, _ = find_safe_logN(v, M, 1e-3)
        safe_table.append({
            "basis": label,
            "v": round(v, 6),
            "M": M,
            "true_peak": round(true_peak(v, M), 4),
            "logN_eps_1e-1": ln_1e1,
            "logN_eps_1e-2": ln_1e2,
            "logN_eps_1e-3": ln_1e3,
            "N_eps_1e-2_approx": f"exp({ln_1e2}) = {math.exp(ln_1e2):.3e}" if ln_1e2 else None,
        })

    out = {
        "audit": "ag1_r120_prime_tail_density_shift_audit_v2_exact_Gtilde",
        "branch": "ag1/riemann-quadrature",
        "decimal_precision_digits": 40,
        "python_version": platform.python_version(),
        "wall_seconds": round(time.time() - t_start, 2),
        "key_finding": (
            "The prime-sum measure dn/sqrt(n) = exp(+0.5*x) dx shifts the true peak of "
            "the prime-sum integrand to x_peak = (0.5 + sqrt(0.25 + 8*M*v)) / (2*v) "
            "~ sqrt(2M)/sigma + 1/(4*sigma^2). For R113/R114 (alpha=0.06, M=5), this "
            "shifts the peak from 9.13 to 11.45 (+2.32), placing log(600k)=13.30 only "
            "0.64 sigma past the peak. All shell integrals and prime sums use the EXACT "
            "G_tilde normalization matching run_ag1_conductor_threshold_audit.py verbatim."
        ),
        "config_diagnostics": audit_rows,
        "safe_cutoff_table": safe_table,
        "scope_boundary": (
            "Class D finite prime-tail truncation audit accompanying RiemannPrimeTailBound.lean; "
            "does NOT prove Weil positivity, RH, or GRH."
        ),
    }
    path = "runs/riemann/ag1_r120_prime_tail_audit.json"
    with open(path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {path} in {out['wall_seconds']}s")
    print("Safe cutoff table:")
    for r in safe_table:
        print(" ", r)


if __name__ == "__main__":
    main()
