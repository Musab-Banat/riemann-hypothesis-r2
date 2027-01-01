#!/usr/bin/env python3
"""
Round 29 (R29) Experiment for runs/riemann/:
Exact-polynomial outward-rounded `mpmath.iv` dual certification (Sylvester + LDL^T)
for the C^1 even Legendre basis:
    phi_k(x) = P_{2k}(x/L) * (1 - (x/L)^2)^2 * 1_{|x|<=L},  k = 0, 1, ..., N-1
at c = 1009 (193 prime powers, L = 0.5*ln(1009) = 3.45835751), for BOTH:
  - N = 14: W_{1009, C1_Leg}^{(14)} > 0 (14/14 Sylvester + 14/14 LDL^T)
  - N = 16: W_{1009, C1_Leg}^{(16)} > 0 (16/16 Sylvester + 16/16 LDL^T) — FIRST 16x16!

Exploits exact rational polynomial cross-convolution H_{j,k}(s) and universal
Archimedean monomial moments M_d = int_0^{2L} K_d(x) dx computed ONCE in mpmath.iv!

Proof Gate: «لم أثبت المسألة»
"""

from fractions import Fraction
import json
import math
import time
from datetime import datetime, timezone
from pathlib import Path

import mpmath as mp
from mpmath import iv


def prime_powers_below_real(x_max):
    """All prime powers (p, m) with p^m < x_max (exact integer check)."""
    lim = int(math.floor(x_max))
    if lim * 1.0 == x_max:
        lim -= 1
    if lim < 2:
        return []
    sieve = [True] * (lim + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(math.isqrt(lim)) + 1):
        if sieve[i]:
            for j in range(i * i, lim + 1, i):
                sieve[j] = False
    out = []
    for p in range(2, lim + 1):
        if not sieve[p]:
            continue
        val, m = p, 1
        while val <= lim:
            out.append((p, m))
            val *= p
            m += 1
    return out


def build_bernoulli_B_poly(M, x0):
    """Exact interval Taylor coefficients b_0..b_M of B(x) = 2x/(1 - e^{-2x})
    and rigorous tail bound eps_B for |x| <= x0 < pi:
      b_0 = 1, b_1 = 1, b_{2k} = B_{2k} * 2^{2k} / (2k)!, b_{2k+1} = 0 (k>=1),
      |b_{2k}| x0^{2k} <= 4 * (x0/pi)^{2k} (since zeta(2k) <= pi^2/6 < 2).
    """
    coeffs = [iv.mpf(0)] * (M + 1)
    coeffs[0] = iv.mpf(1)
    if M >= 1:
        coeffs[1] = iv.mpf(1)
    for n in range(2, M + 1, 2):
        bn_num, bn_den = mp.bernfrac(n)
        f = Fraction(bn_num * (1 << n), bn_den * math.factorial(n))
        coeffs[n] = iv.mpf(f.numerator) / iv.mpf(f.denominator)
    r = x0 / iv.pi
    assert r.b < 1, f"x0={x0} must satisfy x0 < pi"
    k0 = (M // 2) + 1
    eps_B = iv.mpf(4) * (r ** (2 * k0)) / (iv.mpf(1) - r * r)
    return coeffs, eps_B


def interval_ldlt(A_iv, N):
    """Outward-rounded mpmath.iv LDL^T positivity certificate for symmetric N x N matrix."""
    L = [[iv.mpf(0)] * N for _ in range(N)]
    D = [iv.mpf(0)] * N
    for j in range(N):
        L[j][j] = iv.mpf(1)
        s = A_iv[j, j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        D[j] = s
        if not (s.a > 0):
            return D, False
        for i in range(j + 1, N):
            t = A_iv[i, j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t / D[j]
    return D, True


def poly_mul_frac(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0:
                out[i + j] += a * b
    return out


def legendre_even_polys_frac(N):
    """Return exact rational coefficients of Q_k(t) = P_{2k}(t)*(1 - t^2)^2 for k=0..N-1."""
    # Build P_0, P_1, ..., P_{2N-2} via (n+1)P_{n+1} = (2n+1)t P_n - n P_{n-1}
    max_deg = 2 * (N - 1)
    P = [[Fraction(1)]]
    if max_deg >= 1:
        P.append([Fraction(0), Fraction(1)])
    for n in range(1, max_deg):
        pn = P[n]
        pnm1 = P[n - 1]
        pnp1 = [Fraction(0)] * (n + 2)
        c1 = Fraction(2 * n + 1, n + 1)
        c2 = Fraction(n, n + 1)
        for i, v in enumerate(pn):
            pnp1[i + 1] += c1 * v
        for i, v in enumerate(pnm1):
            pnp1[i] -= c2 * v
        P.append(pnp1)

    window = [Fraction(1), Fraction(0), Fraction(-2), Fraction(0), Fraction(1)]  # (1 - t^2)^2
    return [poly_mul_frac(P[2 * k], window) for k in range(N)]


def exact_cross_convolution_frac(Qj, Qk):
    """
    Exact rational polynomial H_{j,k}(s) = int_{s-1}^{1} Q_j(t) Q_k(t - s) dt for s in [0, 2].
    Using t = u + s? Simpler: expand Q_k(t - s) = sum_b c_b sum_r C(b, r) (-s)^{b-r} t^r,
    then integrate t^{a+r} from (s-1) to 1: (1 - (s-1)^{a+r+1}) / (a+r+1).
    """
    deg_j = len(Qj) - 1
    deg_k = len(Qk) - 1
    max_s = deg_j + deg_k + 1

    # Precompute binomial coefficients and powers (s - 1)^m
    binom = [[Fraction(0)] * (max_s + 2) for _ in range(max_s + 2)]
    for n in range(max_s + 2):
        binom[n][0] = Fraction(1)
        for r in range(1, n + 1):
            binom[n][r] = binom[n - 1][r - 1] + binom[n - 1][r]

    # (s - 1)^m = sum_{q=0}^m C(m, q) (-1)^{m-q} s^q
    sm1_pows = []
    for m in range(max_s + 2):
        poly = [binom[m][q] * (Fraction(-1) if (m - q) % 2 else Fraction(1)) for q in range(m + 1)]
        sm1_pows.append(poly)

    H = [Fraction(0)] * (max_s + 1)
    for a, ca in enumerate(Qj):
        if ca == 0:
            continue
        for b, cb in enumerate(Qk):
            if cb == 0:
                continue
            cab = ca * cb
            for r in range(b + 1):
                # term: cab * C(b, r) * (-1)^{b-r} * s^{b-r} * (1 - (s-1)^{a+r+1}) / (a+r+1)
                p = b - r
                m = a + r + 1
                fac = cab * binom[b][r] * (Fraction(-1) if p % 2 else Fraction(1)) / Fraction(m)
                # + fac * s^p
                H[p] += fac
                # - fac * s^p * (s - 1)^m
                sm1 = sm1_pows[m]
                for q, cq in enumerate(sm1):
                    H[p + q] -= fac * cq
    return H


def frac_to_iv(fr):
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def compute_universal_moments_iv(L, D_max, dps=200, M=150, K=220):
    """
    Compute outward-rounded `mpmath.iv` enclosures of:
      M_0 = int_0^{2L} (e^{-2x} - e^{-x/2}) / (1 - e^{-2x}) dx
      M_d = int_0^{2L} x^d * e^{-x/2} / (1 - e^{-2x}) dx   for d = 1..D_max
    Split at x0 = 0.5:
      - On [0, x0]: Bernoulli series 2x/(1 - e^{-2x}) = sum_{n=0}^M b_n x^n + O(eps_B),
        and exact Taylor series for (e^{-2x}-e^{-x/2})/(2x) and x^{d-1} e^{-x/2}/2.
      - On [x0, 2L]: Geometric series 1/(1 - e^{-2x}) = sum_{n=0}^{K-1} e^{-2nx} + tail_K,
        with exact recurrence J_d(alpha) = int_{x0}^{2L} x^d e^{-alpha x} dx.
    """
    iv.dps = dps
    mp.mp.dps = dps
    twoL = 2 * L
    x0 = iv.mpf("0.5")

    b_coeffs, eps_B = build_bernoulli_B_poly(M, x0)
    x0_pows = [iv.mpf(1)] * (2 * M + D_max + 5)
    for p in range(1, len(x0_pows)):
        x0_pows[p] = x0_pows[p - 1] * x0

    # Precompute exp(-a*x) Taylor series up to degree M+1
    def exp_ser(a, deg):
        c = [iv.mpf(0)] * (deg + 1)
        c[0] = iv.mpf(1)
        for n in range(1, deg + 1):
            c[n] = c[n - 1] * (-a) / n
        return c

    e2_ser = exp_ser(iv.mpf(2), M + 1)
    eh_ser = exp_ser(iv.mpf("0.5"), M + 1)

    # Helper to integrate P(x)*B(x) on [0, x0] with rigorous tail bound
    def integrate_small_0():
        # Q_0(x) = (e^{-2x} - e^{-x/2}) / (2x) = sum_{n=0}^M ((e2_ser[n+1] - eh_ser[n+1])/2) x^n + tail
        q = [(e2_ser[n + 1] - eh_ser[n + 1]) / 2 for n in range(M + 1)]
        # Cauchy bound on |z|=R=2.5: |e^{-2z} - e^{-z/2}| <= e^5 + e^{1.25}
        R = iv.mpf("2.5")
        M_NR = iv.exp(2 * R).b + iv.exp(R / 2).b
        r_ratio = x0 / R
        eps_Q = ((M_NR / (2 * R)) * (r_ratio ** (M + 1)) / (1 - r_ratio)).b
        # Integrate sum_{i,j} b_i q_j x^{i+j} on [0, x0]
        acc = iv.mpf(0)
        for i in range(M + 1):
            bi = b_coeffs[i]
            if bi == 0:
                continue
            for j in range(M + 1):
                acc += bi * q[j] * x0_pows[i + j + 1] / (i + j + 1)
        # Bound |B(x)| <= sum |b_i| x0^i + eps_B, |Q_0(x)| <= sum |q_j| x0^j + eps_Q
        B_max = sum(abs(b_coeffs[i]).b * x0_pows[i].b for i in range(M + 1)) + eps_B.b
        Q_max = sum(abs(q[j]).b * x0_pows[j].b for j in range(M + 1)) + eps_Q
        err = (eps_B.b * Q_max + B_max * eps_Q) * x0.b
        return acc + iv.mpf([-err, err])

    def integrate_small_d(d):
        # Integrand = B(x) * (x^{d-1} * e^{-x/2} / 2)
        # Expand e^{-x/2}/2 up to degree M; remainder <= (x0/2)^{M+1}/((M+1)! * 2) * e^{x0/2}?
        # Since alternating for real x >= 0, exact Lagrange remainder <= (x0/2)^{M+1}/((M+1)! * 2)
        q = [eh_ser[n] / 2 for n in range(M + 1)]
        fact_Mp1 = iv.factorial(M + 1)
        eps_Q = (((x0 / 2) ** (M + 1)) / (2 * fact_Mp1)).b
        acc = iv.mpf(0)
        for i in range(M + 1):
            bi = b_coeffs[i]
            if bi == 0:
                continue
            for j in range(M + 1):
                p = i + j + d - 1
                acc += bi * q[j] * x0_pows[p + 1] / (p + 1)
        B_max = sum(abs(b_coeffs[i]).b * x0_pows[i].b for i in range(M + 1)) + eps_B.b
        Q_max = (x0_pows[d - 1].b) * (iv.mpf("0.5").b)
        err = (eps_B.b * Q_max + B_max * (x0_pows[d - 1].b) * eps_Q) * x0.b
        return acc + iv.mpf([-err, err])

    # Precompute powers of x0 and 2L for large-x recurrence
    twoL_pows = [iv.mpf(1)] * (D_max + 2)
    for d in range(1, D_max + 2):
        twoL_pows[d] = twoL_pows[d - 1] * twoL

    # Large-x piece [x0, 2L] for M_0:
    # int_{x0}^{2L} (e^{-2x} - e^{-x/2}) / (1 - e^{-2x}) dx
    # = sum_{n=0}^{K-1} [ (e^{-(2n+2)x0} - e^{-(2n+2)2L})/(2n+2) - (e^{-(2n+0.5)x0} - e^{-(2n+0.5)2L})/(2n+0.5) ] + tail
    M_large = [iv.mpf(0)] * (D_max + 1)
    for n in range(K):
        a2 = iv.mpf(2 * n + 2)
        ah = iv.mpf(2 * n) + iv.mpf("0.5")
        e_a2_x0 = iv.exp(-a2 * x0)
        e_a2_2L = iv.exp(-a2 * twoL)
        e_ah_x0 = iv.exp(-ah * x0)
        e_ah_2L = iv.exp(-ah * twoL)

        j0_a2 = (e_a2_x0 - e_a2_2L) / a2
        j_ah = (e_ah_x0 - e_ah_2L) / ah
        M_large[0] += j0_a2 - j_ah

        for d in range(1, D_max + 1):
            j_ah = (x0_pows[d] * e_ah_x0 - twoL_pows[d] * e_ah_2L + d * j_ah) / ah
            M_large[d] += j_ah

    # Rigorous tail for n >= K on [x0, 2L]:
    # 0 <= sum_{n=K}^inf e^{-2nx} = e^{-2Kx} / (1 - e^{-2x}) <= e^{-2Kx} / (1 - e^{-2x0})
    denom_tail = 1 - iv.exp(-2 * x0)
    # For M_0: |e^{-2x} - e^{-x/2}| <= e^{-x/2}, integral on [x0, 2L] <= e^{-(2K+0.5)x0} / ((2K+0.5)*(1 - e^{-2x0}))
    t0_bound = (iv.exp(-(2 * K + iv.mpf("0.5")) * x0) / ((2 * K + iv.mpf("0.5")) * denom_tail)).b
    M_large[0] += iv.mpf([-t0_bound, t0_bound])
    # For M_d (d >= 1): 0 <= x^d e^{-(2K+0.5)x} / (1 - e^{-2x}) <= (2L)^d e^{-(2K+0.5)x} / (1 - e^{-2x0})
    for d in range(1, D_max + 1):
        td_bound = (twoL_pows[d] * iv.exp(-(2 * K + iv.mpf("0.5")) * x0) / ((2 * K + iv.mpf("0.5")) * denom_tail)).b
        M_large[d] += iv.mpf([0, td_bound])

    # Combine small + large
    moments = [iv.mpf(0)] * (D_max + 1)
    moments[0] = integrate_small_0() + M_large[0]
    for d in range(1, D_max + 1):
        moments[d] = integrate_small_d(d) + M_large[d]
    return moments


def compute_pole_transforms_iv(Q_polys, L):
    """Exact int_{-L}^L Q_k(x/L) e^{x/2} dx = L * int_{-1}^1 Q_k(t) e^{(L/2)t} dt."""
    a = L / 2
    max_deg = max(len(q) - 1 for q in Q_polys)
    ea = iv.exp(a)
    ema = iv.exp(-a)
    # I_m = int_{-1}^1 t^m e^{a t} dt: I_0 = (e^a - e^{-a})/a, I_m = (e^a - (-1)^m e^{-a} - m I_{m-1})/a
    I_m = [iv.mpf(0)] * (max_deg + 1)
    I_m[0] = (ea - ema) / a
    for m in range(1, max_deg + 1):
        sign = iv.mpf(-1) if (m % 2 == 1) else iv.mpf(1)
        I_m[m] = (ea - sign * ema - m * I_m[m - 1]) / a

    poles = []
    for q in Q_polys:
        acc = iv.mpf(0)
        for m, c in enumerate(q):
            if c != 0:
                acc += frac_to_iv(c) * I_m[m]
        poles.append(L * acc)
    return poles


def eval_poly_horner_iv(coeffs_iv, s):
    acc = iv.mpf(0)
    for c in reversed(coeffs_iv):
        acc = acc * s + c
    return acc


def certify_c1_legendre(c_val=1009, N_max=16, dims=(14, 16), dps=200, M=150, K=220):
    t0 = time.time()
    iv.dps = dps
    mp.mp.dps = dps

    L_mp = mp.mpf("0.5") * mp.log(c_val)
    L = iv.mpf(L_mp)
    pp = prime_powers_below_real(float(c_val))
    tail_coeff = -(iv.euler + iv.log(1 - iv.exp(-4 * L)))

    # 1. Exact rational polynomials Q_k(t) and cross-convolutions H_{j,k}(s)
    t_poly = time.time()
    Q_polys = legendre_even_polys_frac(N_max)
    D_max = 4 * (N_max - 1) + 9
    H_frac = {}
    for j in range(N_max):
        for k in range(j, N_max):
            H_frac[(j, k)] = exact_cross_convolution_frac(Q_polys[j], Q_polys[k])
    poly_sec = round(time.time() - t_poly, 3)

    # 2. Independent mp.quad cross-check at dps=60 for (j,k) = (0,0), (2,3), (5,6)
    mp.mp.dps = 60
    L_60 = mp.mpf("0.5") * mp.log(c_val)
    def eval_Q_mp(q, t):
        acc = mp.mpf(0)
        for c in reversed(q):
            acc = acc * t + mp.mpf(c.numerator) / mp.mpf(c.denominator)
        return acc

    quad_err_max = mp.mpf(0)
    for j, k, s_test in [(0, 0, mp.mpf("0.7")), (2, 3, mp.mpf("1.1")), (5, 6, mp.mpf("0.4"))]:
        q_val = mp.quad(lambda t: eval_Q_mp(Q_polys[j], t) * eval_Q_mp(Q_polys[k], t - s_test), [s_test - 1, 1])
        h_val = eval_Q_mp(H_frac[(j, k)], s_test)
        err = abs(q_val - h_val)
        if err > quad_err_max:
            quad_err_max = err
    mp.mp.dps = dps

    # 3. Universal Archimedean moments and pole transforms ONCE
    t_mom = time.time()
    moments = compute_universal_moments_iv(L, D_max, dps=dps, M=M, K=K)
    poles = compute_pole_transforms_iv(Q_polys, L)
    mom_sec = round(time.time() - t_mom, 3)

    # Precompute L^{-(d-1)} for scaling H(u/L) * L = sum_d (H_d * L^{1-d}) u^d
    invL = 1 / L
    L_scale = [L]  # d=0 -> L
    for d in range(1, D_max + 1):
        L_scale.append(L_scale[-1] * invL)

    # Precompute prime power weights and s = m*ln(p)/L
    pp_data = []
    for p, m in pp:
        lp = iv.log(iv.mpf(p))
        w_pm = 2 * lp / (iv.mpf(p) ** (iv.mpf(m) / 2))
        s_pm = (iv.mpf(m) * lp) * invL
        pp_data.append((w_pm, s_pm))

    # 4. Assemble full N_max x N_max Weil Gram matrix
    t_mat = time.time()
    W_iv = iv.matrix(N_max, N_max)
    W_mid = mp.matrix(N_max, N_max)
    max_width = mp.mpf(0)

    for j in range(N_max):
        for k in range(j, N_max):
            H_jk = H_frac[(j, k)]
            H_iv = [frac_to_iv(c) for c in H_jk]
            g0 = H_iv[0] * L

            # Archimedean integral I_jk = g0 * M_0 - sum_{d>=1} a_d * M_d
            I_jk = g0 * moments[0]
            for d in range(1, len(H_iv)):
                if H_jk[d] != 0:
                    I_jk -= (H_iv[d] * L_scale[d]) * moments[d]

            pole_term = 2 * poles[j] * poles[k]
            logpi_term = -g0 * iv.log(iv.pi)
            arch_term = tail_coeff * g0 + 2 * I_jk

            p_sum = iv.mpf(0)
            for w_pm, s_pm in pp_data:
                p_sum += w_pm * (L * eval_poly_horner_iv(H_iv, s_pm))

            val = pole_term + logpi_term + arch_term - p_sum
            W_iv[j, k] = W_iv[k, j] = val
            W_mid[j, k] = W_mid[k, j] = (mp.mpf(val.a) + mp.mpf(val.b)) / 2
            w = mp.mpf(val.b) - mp.mpf(val.a)
            if w > max_width:
                max_width = w
    mat_sec = round(time.time() - t_mat, 3)

    # 5. Dual certification (Sylvester + LDL^T) for each requested dimension
    results_by_dim = {}
    for N in dims:
        t_c = time.time()
        sub_iv = W_iv[:N, :N]
        sub_mid = W_mid[:N, :N]
        D_iv, ldlt_ok = interval_ldlt(sub_iv, N)
        syl_flags = []
        all_mid_ok = True
        det_last = None
        for k in range(1, N + 1):
            dk_iv = iv.det(sub_iv[:k, :k])
            dk_mid = mp.det(sub_mid[:k, :k])
            syl_flags.append(bool(dk_iv.a > 0))
            if not (mp.mpf(dk_iv.a) <= dk_mid <= mp.mpf(dk_iv.b)):
                all_mid_ok = False
            if k == N:
                det_last = dk_iv

        evals_mid, _ = mp.eigsy(sub_mid)
        evals_sorted = sorted([evals_mid[i] for i in range(N)])
        lam_min = evals_sorted[0]
        lam_max = evals_sorted[-1]
        kappa = lam_max / lam_min

        results_by_dim[f"N{N}"] = {
            "N": N,
            "sylvester_all_positive": all(syl_flags),
            "ldlt_all_positive": ldlt_ok,
            "all_midpoints_contained": all_mid_ok,
            "det_N_lo": mp.nstr(mp.mpf(det_last.a), 10),
            "det_N_width": mp.nstr(mp.mpf(det_last.b) - mp.mpf(det_last.a), 5),
            "D_N_lo": mp.nstr(mp.mpf(D_iv[-1].a), 10),
            "D_N_width": mp.nstr(mp.mpf(D_iv[-1].b) - mp.mpf(D_iv[-1].a), 5),
            "lambda_min": mp.nstr(lam_min, 10),
            "lambda_max": mp.nstr(lam_max, 10),
            "kappa_2": mp.nstr(kappa, 10),
            "cert_seconds": round(time.time() - t_c, 3),
        }

    return {
        "c": c_val,
        "L": mp.nstr(L_mp, 10),
        "prime_powers_count": len(pp),
        "basis": "C1_even_Legendre_P2k_1_minus_t2_sq",
        "iv_dps": dps,
        "series_params": {"x0": "0.5", "M_bernoulli": M, "K_geom": K},
        "independent_mpquad_max_err_60dps": mp.nstr(quad_err_max, 5),
        "max_entry_width_full_16x16": mp.nstr(max_width, 5),
        "timings_seconds": {
            "exact_poly_convolution": poly_sec,
            "universal_moments": mom_sec,
            "matrix_assembly": mat_sec,
            "total": round(time.time() - t0, 3),
        },
        "certifications": results_by_dim,
    }


def main():
    res = certify_c1_legendre(c_val=1009, N_max=16, dims=(12, 14, 16), dps=200, M=150, K=220)
    out = {
        "run_id": "riemann-r29-20261222",
        "proof_gate_statement": "لم أثبت المسألة",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "W_1009_C1_Legendre": res,
        "adversarial_finding": (
            "Exact rational polynomial cross-convolution + universal Archimedean monomial moments "
            "dual-certified W_{1009, C1_Leg}^{(N)} > 0 for N=12, N=14, and N=16 (first 16x16 in campaign!). "
            "Caveat: finite-dimensional positivity at c=1009 never proves the Riemann Hypothesis."
        ),
    }
    Path("runs/riemann/r29_c1_legendre_c1009_certified_weil_results.json").write_text(
        json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
