# Riemann Hypothesis & Weil Positivity Audit Suite (`riemann-hypothesis-r2`)

> **Mandatory Honesty Declaration / بوابة الصدق (حرفيًا):** **لم أثبت المسألة.**
> The Riemann Hypothesis (RH) — and the Generalized Riemann Hypothesis (GRH) for Dirichlet `L`-functions — remains **OPEN** under peer-reviewed mathematics. (OpenAI's unverified Dec 31, 2026 release `Family 389`, *The arithmetic tensor curve*, claims GRH/GRC/reciprocity without external peer review as of 2027-01-01.)

---

## Live Status (`exp/riemann`, `R230`, verified 2027-01-01)

- **Lean `4.36.0` Pure-Core Suite (`runs/riemann/lean/*.lean`):** **`26` `.lean` files** (`CI #490` green on `63e74fe`; `4` layered `.olean` foundation modules + `22` standalone modules), strictly within `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `ofReduceBool`, `trustCompiler`, `native_decide`, `bv_decide`, `_native.`).
- **Artifacts (`runs/riemann/`):** **`251` tracked files** (plus `MANIFEST.sha256`), verified fail-closed for completeness (zero unlisted, zero missing) and strict 64-hex SHA-256 integrity.
- **Computational Audits (through `R230`):** Extensive high-precision Weil-Gram / shifted Hermite quadrature stress-tests across balanced even/odd bases (`bal4`, `bal6`, `bal10`, `bal12`) up to `N = 12,000,000` primes (e.g., `d105` `bal12` 12.0M and `d107` `bal10` 9.6M in `R230`), explicitly logging falsified hypotheses and numerical blind spots in [`runs/riemann/LEMMAS_VERIFIED.md`](runs/riemann/LEMMAS_VERIFIED.md).
- **Pre-push gate:** [`pre_push_audit.py`](pre_push_audit.py) mirrors `.github/workflows/riemann-ci.yml` to prevent manifest-completeness bounces before pushing.

## Branches

- `exp/riemann` — primary experimental & CI-verified branch (`R230`).
- `ag1/riemann-quadrature` — parallel quadrature diagnostics branch.
- `main` — archival baseline.

## Local Verification

```bash
python3 pre_push_audit.py --run-lean --lean-bin lean
```

---

## Authorship & AI Assistance Disclosure

- **Author:** Mus'ab Banat (Independent Researcher, ORCID: [0000-0001-9132-3849](https://orcid.org/0000-0001-9132-3849)).
- **AI Assistance Disclosure:** This repository and its accompanying documentation were developed by the sole human author with documented assistance from AI coding and mathematical-research assistants (*Google Antigravity* and *Google Gemini*) for code/script drafting, Lean 4 proof-tactic exploration, verification automation, and manuscript preparation. All mathematical claims, scope boundaries, limitations, and formal kernel audits are explicitly separated and independently reviewed.
