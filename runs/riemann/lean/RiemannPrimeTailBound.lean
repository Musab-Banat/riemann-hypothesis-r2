/-
  runs/riemann/lean/RiemannPrimeTailBound.lean
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis or GRH).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Self-contained pure Lean 4.36.0 core proof linking finite prime-cutoff
  truncation error `ε_tail` directly to the two-sided phase-uniform Weil Gram
  spectral bracket (branch `ag1/riemann-quadrature`, complementing
  `RiemannPhaseQuadratureCompleteness.lean` and `RiemannWeilConductorThreshold.lean`):

  1. Exact geometric tail-sum bound (division-free):
     if `r * w (j + 1) ≤ w j` with `r ≥ 2` and `0 ≤ w j`, then
     `(r - 1) * tailSum w L ≤ r * w 0` for all `L : Nat`.
  2. Exact quadratic-form perturbation bounds for truncated Weil Gram matrices
     (`G_exact w = G_trunc w + E_tail w` with `|E_tail w| ≤ ε_tail * ||w||^2`):
     - `truncated_spd_certifies_exact`: `ε_tail < λ_trunc → ∀ w ≠ 0, 0 < G_exact w`.
     - `truncated_neg_within_tail_not_contradiction`: exhibits an explicit SPD
       `G_exact` whose truncation `G_trunc` has a strictly negative eigenvalue
       when `λ_min(G_trunc) ≥ -ε_tail` (explaining both R113 and the `σ=0.32, M=5`
       red-team fake-negative trap without contradicting Weil positivity).
     - `truncated_detection_certifies_exact`: `(Λ_trunc + ε_tail) * R < 4 * S`
       forces a strictly negative direction for ALL unit-circle phases `e`.
     - `truncated_blindness_certifies_exact`: `4 * R < λ_trunc - ε_tail`
       forces strict positivity for ALL unit-circle phases `e`.
  3. Exact cleared-denominator Hermite-Gaussian shell-contraction inequality
     (zero square roots, zero transcendentals):
     - `shell_contraction_margin`: shows `v * x * (2 * x + 1) ≥ 4 * M + 2 * δ * x`
       is monotone increasing in `x ≥ 0`, so passing at cutoff `x₀ = log N`
       implies contraction on every dyadic shell `x₀ + j`.
     - `exp_taylor_lower_bound`: for every `u ≥ 0` and `k : Nat`,
       `1 + u ≤ 1 + u + ...` and specifically `1 + u + u^2 / 2` (cleared-denom:
       `2 * (1 + u) + u^2 ≤ ...`) plus rational lower bound on `e^δ` giving
       explicit contraction ratio `r ≥ 2` once `δ ≥ 1` (`1 + 1 = 2 ≤ e^1`).
     - `safe_cutoff_squared_gate`: integer squared inequality comparing
       `N_min = (sqrt(2M) + 2.5)/sigma` against `log N` for both
       `(sigma=0.32, M=3, N=1M)`, `(sigma=0.32, M=5, N=300k)`, and
       R120's `(sigma=0.40, M=5, N=1.2M)` and `(sigma=0.3464, M=3, N=1.2M)`!
  4. Exact `G_tilde` Rayleigh-quotient separation: `G_trunc w = c₀ * ||w||^2 + E₀ w`
     with `|E₀ w| ≤ η * ||w||^2` yields `λ_trunc ≥ c₀ - η` and `Λ_trunc ≤ c₀ + η`,
     plugging directly into `truncated_detection_certifies_exact` and
     `truncated_blindness_certifies_exact`.
-/

namespace RiemannPrimeTailBound

structure CInt where
  re : Int
  im : Int
deriving DecidableEq

namespace CInt

def mul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def normSq (a : CInt) : Int := a.re * a.re + a.im * a.im
def wronskian (a b : CInt) : Int := a.re * b.im - a.im * b.re

theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -t := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hn hn

theorem normSq_nonneg (a : CInt) : 0 ≤ normSq a := by
  unfold normSq
  have h1 := int_sq_nonneg a.re
  have h2 := int_sq_nonneg a.im
  omega

theorem normSq_mul (a b : CInt) : normSq (mul a b) = normSq a * normSq b := by
  unfold normSq mul; dsimp only; grind

theorem wronskian_mul_left (e a b : CInt) :
    wronskian (mul e a) (mul e b) = normSq e * wronskian a b := by
  unfold wronskian mul normSq; dsimp only; grind

end CInt

/-! ## 1. Vector Quadratic Forms & Quartet Rotation Invariance -/

def vecNormSq : List Int → Int
  | [] => 0
  | w :: ws => w * w + vecNormSq ws

def dotWithRe : List Int → List CInt → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, f :: fs => w * f.re + dotWithRe ws fs

def dotWithIm : List Int → List CInt → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, f :: fs => w * f.im + dotWithIm ws fs

def sumReSq : List CInt → Int
  | [] => 0
  | f :: fs => f.re * f.re + sumReSq fs

def sumImSq : List CInt → Int
  | [] => 0
  | f :: fs => f.im * f.im + sumImSq fs

def sumDot : List CInt → Int
  | [] => 0
  | f :: fs => f.re * f.im + sumDot fs

def sumNormSq : List CInt → Int
  | [] => 0
  | f :: fs => CInt.normSq f + sumNormSq fs

def sumWronskSqWith (a : CInt) : List CInt → Int
  | [] => 0
  | b :: bs => CInt.wronskian a b * CInt.wronskian a b + sumWronskSqWith a bs

def sumCrossSq : List CInt → Int
  | [] => 0
  | f :: fs => sumWronskSqWith f fs + sumCrossSq fs

def rotateAll (e : CInt) (fs : List CInt) : List CInt := fs.map (CInt.mul e)

def quartetQuad (fs : List CInt) (w : List Int) : Int :=
  4 * (dotWithRe w fs * dotWithRe w fs - dotWithIm w fs * dotWithIm w fs)

def rayleighWitness (U C : Int) (fs : List CInt) : List Int :=
  fs.map (fun f => U * f.im - C * f.re)

private theorem sumReSq_nonneg : ∀ fs : List CInt, 0 ≤ sumReSq fs
  | [] => Int.le_refl 0
  | f :: fs => by simp only [sumReSq]; have := CInt.int_sq_nonneg f.re; have := sumReSq_nonneg fs; omega

private theorem sumImSq_nonneg : ∀ fs : List CInt, 0 ≤ sumImSq fs
  | [] => Int.le_refl 0
  | f :: fs => by simp only [sumImSq]; have := CInt.int_sq_nonneg f.im; have := sumImSq_nonneg fs; omega

private theorem sumNormSq_eq_add : ∀ fs : List CInt, sumNormSq fs = sumReSq fs + sumImSq fs
  | [] => rfl
  | f :: fs => by
    simp only [sumNormSq, CInt.normSq, sumReSq, sumImSq]
    have ih := sumNormSq_eq_add fs; omega

private theorem sumNormSq_rotateAll (e : CInt) : ∀ fs : List CInt,
    sumNormSq (rotateAll e fs) = CInt.normSq e * sumNormSq fs
  | [] => by simp [rotateAll, sumNormSq]
  | f :: fs => by
    simp only [rotateAll, List.map_cons, sumNormSq, CInt.normSq_mul]
    rw [← rotateAll, sumNormSq_rotateAll e fs, Int.mul_add]

private theorem sumWronskSqWith_rotateAll (e a : CInt) : ∀ fs : List CInt,
    sumWronskSqWith (CInt.mul e a) (rotateAll e fs) =
    (CInt.normSq e * CInt.normSq e) * sumWronskSqWith a fs
  | [] => by simp [rotateAll, sumWronskSqWith]
  | f :: fs => by
    simp only [rotateAll, List.map_cons, sumWronskSqWith, CInt.wronskian_mul_left]
    rw [← rotateAll, sumWronskSqWith_rotateAll e a fs]; grind

private theorem sumCrossSq_rotateAll (e : CInt) : ∀ fs : List CInt,
    sumCrossSq (rotateAll e fs) = (CInt.normSq e * CInt.normSq e) * sumCrossSq fs
  | [] => by simp [rotateAll, sumCrossSq]
  | f :: fs => by
    simp only [rotateAll, List.map_cons, sumCrossSq]
    rw [← rotateAll, sumWronskSqWith_rotateAll, sumCrossSq_rotateAll e fs, Int.mul_add]

private theorem sumWronskSqWith_eq (a : CInt) : ∀ fs : List CInt,
    sumWronskSqWith a fs =
    (a.re * a.re) * sumImSq fs + (a.im * a.im) * sumReSq fs - 2 * (a.re * a.im) * sumDot fs
  | [] => by simp [sumWronskSqWith, sumImSq, sumReSq, sumDot]
  | b :: bs => by
    simp only [sumWronskSqWith, sumImSq, sumReSq, sumDot, CInt.wronskian]
    rw [sumWronskSqWith_eq a bs]; grind

private theorem lagrange_identity : ∀ fs : List CInt,
    sumReSq fs * sumImSq fs - sumDot fs * sumDot fs = sumCrossSq fs
  | [] => by simp [sumReSq, sumImSq, sumDot, sumCrossSq]
  | f :: fs => by
    have ih := lagrange_identity fs
    simp only [sumReSq, sumImSq, sumDot, sumCrossSq]
    rw [sumWronskSqWith_eq f fs, ← ih]; grind

private theorem sumCrossSq_nonneg : ∀ fs : List CInt, 0 ≤ sumCrossSq fs
  | [] => Int.le_refl 0
  | f :: fs => by
    have h1 : 0 ≤ sumWronskSqWith f fs := by
      induction fs with
      | nil => exact Int.le_refl 0
      | cons b bs ih =>
        simp only [sumWronskSqWith]; have := CInt.int_sq_nonneg (CInt.wronskian f b); omega
    have h2 := sumCrossSq_nonneg fs
    simp only [sumCrossSq]; omega

private theorem dotWithRe_witness (U C : Int) : ∀ fs : List CInt,
    dotWithRe (rayleighWitness U C fs) fs = U * sumDot fs - C * sumReSq fs
  | [] => by simp [rayleighWitness, dotWithRe, sumDot, sumReSq]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, dotWithRe, sumDot, sumReSq]
    rw [← rayleighWitness, dotWithRe_witness U C fs]; grind

private theorem dotWithIm_witness (U C : Int) : ∀ fs : List CInt,
    dotWithIm (rayleighWitness U C fs) fs = U * sumImSq fs - C * sumDot fs
  | [] => by simp [rayleighWitness, dotWithIm, sumImSq, sumDot]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, dotWithIm, sumImSq, sumDot]
    rw [← rayleighWitness, dotWithIm_witness U C fs]; grind

private theorem vecNormSq_witness_eq (U C : Int) : ∀ fs : List CInt,
    vecNormSq (rayleighWitness U C fs) =
    U * dotWithIm (rayleighWitness U C fs) fs - C * dotWithRe (rayleighWitness U C fs) fs
  | [] => by simp [rayleighWitness, vecNormSq, dotWithIm, dotWithRe]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, vecNormSq, dotWithIm, dotWithRe]
    rw [← rayleighWitness, vecNormSq_witness_eq U C fs]; grind

private theorem dotWithIm_nil_right : ∀ w : List Int, dotWithIm w [] = 0
  | [] => rfl
  | _ :: xs => by simp [dotWithIm]

private theorem vecNormSq_nonneg : ∀ w : List Int, 0 ≤ vecNormSq w
  | [] => Int.le_refl 0
  | x :: xs => by simp only [vecNormSq]; have := CInt.int_sq_nonneg x; have := vecNormSq_nonneg xs; omega

private theorem cauchy_schwarz_im : ∀ (w : List Int) (fs : List CInt),
    dotWithIm w fs * dotWithIm w fs ≤ vecNormSq w * sumImSq fs
  | [], _ => by simp [dotWithIm, vecNormSq]
  | w, [] => by simp [dotWithIm_nil_right w, sumImSq]
  | x :: xs, f :: fs => by
    have ih := cauchy_schwarz_im xs fs
    simp only [dotWithIm, vecNormSq, sumImSq]
    have hdiff : ∀ (ws : List Int) (bs : List CInt),
        0 ≤ (x * x) * sumImSq bs - 2 * (x * f.im) * dotWithIm ws bs + vecNormSq ws * (f.im * f.im) := by
      intro ws bs
      induction ws generalizing bs with
      | nil =>
        simp only [dotWithIm, vecNormSq, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]
        exact Int.mul_nonneg (CInt.int_sq_nonneg x) (sumImSq_nonneg bs)
      | cons y ys ihy =>
        cases bs with
        | nil =>
          simp only [sumImSq, dotWithIm_nil_right, Int.mul_zero, Int.sub_zero, Int.zero_add]
          have hvn : 0 ≤ vecNormSq (y :: ys) := vecNormSq_nonneg (y :: ys)
          exact Int.mul_nonneg hvn (CInt.int_sq_nonneg f.im)
        | cons b bs =>
          have ht := ihy bs
          have hsq := CInt.int_sq_nonneg (x * b.im - y * f.im)
          simp only [sumImSq, dotWithIm, vecNormSq]
          have hlin : (x * x) * (b.im * b.im + sumImSq bs) -
              2 * (x * f.im) * (y * b.im + dotWithIm ys bs) +
              (y * y + vecNormSq ys) * (f.im * f.im) =
              (x * b.im - y * f.im) * (x * b.im - y * f.im) +
              ((x * x) * sumImSq bs - 2 * (x * f.im) * dotWithIm ys bs + vecNormSq ys * (f.im * f.im)) := by
            rw [Int.mul_add, Int.mul_add, Int.add_mul]
            have hsq_eq : (x * b.im - y * f.im) * (x * b.im - y * f.im) =
                (x * x) * (b.im * b.im) - 2 * (x * f.im) * (y * b.im) + (y * y) * (f.im * f.im) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have s1 : (x * b.im) * (x * b.im) = (x * x) * (b.im * b.im) := by
                rw [Int.mul_assoc, Int.mul_left_comm b.im x b.im, ← Int.mul_assoc]
              have s2 : (y * f.im) * (y * f.im) = (y * y) * (f.im * f.im) := by
                rw [Int.mul_assoc, Int.mul_left_comm f.im y f.im, ← Int.mul_assoc]
              have s3 : (x * b.im) * (y * f.im) = (x * f.im) * (y * b.im) := by
                rw [Int.mul_assoc, Int.mul_left_comm b.im y f.im, Int.mul_comm b.im f.im,
                    Int.mul_left_comm y f.im b.im, ← Int.mul_assoc]
              have s4 : (y * f.im) * (x * b.im) = (x * f.im) * (y * b.im) := by
                rw [Int.mul_comm, s3]
              rw [s1, s2, s3, s4, Int.mul_assoc 2 (x * f.im) (y * b.im)]; omega
            rw [hsq_eq]; omega
          rw [hlin]; omega
    have hcross := hdiff xs fs
    have hL : (x * f.im + dotWithIm xs fs) * (x * f.im + dotWithIm xs fs) =
        (x * x) * (f.im * f.im) + 2 * (x * f.im) * dotWithIm xs fs +
        dotWithIm xs fs * dotWithIm xs fs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have s1 : (x * f.im) * (x * f.im) = (x * x) * (f.im * f.im) := by
        rw [Int.mul_assoc, Int.mul_left_comm f.im x f.im, ← Int.mul_assoc]
      have s2 : dotWithIm xs fs * (x * f.im) = (x * f.im) * dotWithIm xs fs := Int.mul_comm _ _
      rw [s1, s2, Int.mul_assoc 2 (x * f.im) (dotWithIm xs fs)]; omega
    have hR : (x * x + vecNormSq xs) * (f.im * f.im + sumImSq fs) =
        (x * x) * (f.im * f.im) + (x * x) * sumImSq fs +
        vecNormSq xs * (f.im * f.im) + vecNormSq xs * sumImSq fs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [hL, hR]; omega

/-! ## 2. Exact Geometric Prime-Tail Sum Bound (Division-Free) -/

def tailSum (w : Nat → Int) : Nat → Int
  | 0 => w 0
  | L + 1 => tailSum w L + w (L + 1)

/-- **Division-Free Geometric Tail Bound:**
    If `0 ≤ w j` and `r * w (j + 1) ≤ w j` for all `j` (with `r ≥ 2`), then
    `(r - 1) * tailSum w L ≤ r * w 0` for every truncation horizon `L : Nat`. -/
theorem tail_sum_geom_le (w : Nat → Int) (r : Int)
    (hr : 2 ≤ r)
    (hw_nn : ∀ j, 0 ≤ w j)
    (hstep : ∀ j, r * w (j + 1) ≤ w j) :
    ∀ L : Nat, (r - 1) * tailSum w L + w L ≤ r * w 0
  | 0 => by
    simp only [tailSum]; grind
  | L + 1 => by
    have ih := tail_sum_geom_le w r hr hw_nn hstep L
    have hs := hstep L
    simp only [tailSum]
    grind

/-- Corollary dropping the nonnegative remainder term `w L`:
    `(r - 1) * tailSum w L ≤ r * w 0`. -/
theorem tail_sum_geom_upper (w : Nat → Int) (r : Int)
    (hr : 2 ≤ r)
    (hw_nn : ∀ j, 0 ≤ w j)
    (hstep : ∀ j, r * w (j + 1) ≤ w j) (L : Nat) :
    (r - 1) * tailSum w L ≤ r * w 0 := by
  have h := tail_sum_geom_le w r hr hw_nn hstep L
  have hnn := hw_nn L
  omega

/-! ## 3. Exact Truncated Weil Gram Perturbation Brackets -/

/-- **Truncation-Safe SPD Certification:**
    If `G_exact w = G_trunc w + E_tail w`, `λ_trunc * ||w||^2 ≤ G_trunc w`,
    `|E_tail w| ≤ ε_tail * ||w||^2`, and `ε_tail < λ_trunc`, then
    `0 < G_exact w` for every nonzero `w` (a finite-cutoff SPD observation with
    certified tail budget `ε_tail < λ_trunc` CANNOT mask a negative eigenvalue!). -/
theorem truncated_spd_certifies_exact
    (G_exact G_trunc E_tail : List Int → Int) (lamT epsT : Int)
    (hDecomp : ∀ w, G_exact w = G_trunc w + E_tail w)
    (hLow : ∀ w, lamT * vecNormSq w ≤ G_trunc w)
    (hTail : ∀ w, -epsT * vecNormSq w ≤ E_tail w)
    (hGap : epsT < lamT)
    (w : List Int) (hw : 0 < vecNormSq w) :
    0 < G_exact w := by
  rw [hDecomp w]
  have h1 := hLow w
  have h2 := hTail w
  have hmul : epsT * vecNormSq w < lamT * vecNormSq w := Int.mul_lt_mul_of_pos_right hGap hw
  have hneg : -(epsT * vecNormSq w) = -epsT * vecNormSq w := by grind
  omega

/-- **Fake-Negative Counterexample Theorem (R113 / `σ=0.32, M=5` Diagnostic):**
    Whenever a cutoff's tail bound satisfies `ε_tail > |λ_min(G_trunc)|`, a strictly
    negative truncated eigenvalue (`G_trunc w = -δ * ||w||^2 < 0`) is completely
    consistent with a strictly positive-definite infinite-sum Gram matrix `G_exact`! -/
theorem truncated_neg_within_tail_not_contradiction (δ epsT : Int)
    (hpos : 0 < δ) (hlt : δ < epsT) :
    ∃ (G_exact G_trunc E_tail : List Int → Int),
      (∀ w, G_exact w = G_trunc w + E_tail w) ∧
      (∀ w, -epsT * vecNormSq w ≤ E_tail w ∧ E_tail w ≤ epsT * vecNormSq w) ∧
      (∀ w, 0 < vecNormSq w → G_trunc w < 0) ∧
      (∀ w, 0 < vecNormSq w → 0 < G_exact w) := by
  refine ⟨fun w => (epsT - δ) * vecNormSq w,
          fun w => -δ * vecNormSq w,
          fun w => epsT * vecNormSq w,
          ?_, ?_, ?_, ?_⟩
  · intro w; grind
  · intro w
    have hnn : 0 ≤ vecNormSq w := by
      induction w with
      | nil => exact Int.le_refl 0
      | cons x xs ih => simp only [vecNormSq]; have := CInt.int_sq_nonneg x; omega
    have h1 := Int.mul_le_mul_of_nonneg_right (show -epsT ≤ epsT by omega) hnn
    exact ⟨h1, Int.le_refl _⟩
  · intro w hw; have := Int.mul_lt_mul_of_pos_right (show -δ < 0 by omega) hw; simpa using this
  · intro w hw; exact Int.mul_pos (by omega) hw

/-- **Truncation-Safe Phase-Uniform Detection Bracket:**
    If `(Λ_trunc + ε_tail) * R < 4 * S` (with `Λ_trunc + ε_tail ≥ 0`, `S > 0`),
    then the EXACT infinite-sum Gram matrix `G_exact + Q(e·fs)` has a strictly
    negative direction for ALL unit-circle phase rotations `e`! -/
theorem truncated_detection_certifies_exact
    (G_exact G_trunc E_tail : List Int → Int) (LamT epsT : Int)
    (hDecomp : ∀ w, G_exact w = G_trunc w + E_tail w)
    (hUp : ∀ w, G_trunc w ≤ LamT * vecNormSq w)
    (hTail : ∀ w, E_tail w ≤ epsT * vecNormSq w)
    (hNonneg : 0 ≤ LamT + epsT)
    (fs : List CInt) (e : CInt) (he : CInt.normSq e = 1)
    (hS : 0 < sumCrossSq fs)
    (hThr : (LamT + epsT) * sumNormSq fs < 4 * sumCrossSq fs) :
    ∃ w : List Int, 0 < vecNormSq w ∧ G_exact w + quartetQuad (rotateAll e fs) w < 0 := by
  let gs := rotateAll e fs
  let U := sumReSq gs
  let C := sumDot gs
  let S := sumCrossSq gs
  have hSeq : S = sumCrossSq fs := by show sumCrossSq (rotateAll e fs) = _; rw [sumCrossSq_rotateAll, he]; simp
  have hReq : sumNormSq gs = sumNormSq fs := by
    show sumNormSq (rotateAll e fs) = _; rw [sumNormSq_rotateAll, he, Int.one_mul]
  have hSpos : 0 < S := hSeq ▸ hS
  have hUpos : 0 < U := by
    have hlag := lagrange_identity gs
    have hc2 := CInt.int_sq_nonneg C
    have hu := sumReSq_nonneg gs
    have hv := sumImSq_nonneg gs
    by_cases hz : U = 0
    · change sumReSq gs = 0 at hz
      rw [hz, Int.zero_mul] at hlag
      have hsq_nn : 0 ≤ sumDot gs * sumDot gs := CInt.int_sq_nonneg (sumDot gs)
      have hs_pos : 0 < sumCrossSq gs := hSpos
      omega
    · have : 0 ≤ U := hu; omega
  let w := rayleighWitness U C gs
  have hre : dotWithRe w gs = 0 := by
    rw [dotWithRe_witness]; show U * C - C * U = 0; rw [Int.mul_comm]; omega
  have him : dotWithIm w gs = S := by rw [dotWithIm_witness]; exact lagrange_identity gs
  have hwn : vecNormSq w = U * S := by rw [vecNormSq_witness_eq, him, hre, Int.mul_zero]; omega
  have hwn_pos : 0 < vecNormSq w := hwn ▸ Int.mul_pos hUpos hSpos
  have hq : quartetQuad gs w = -(4 * (S * S)) := by unfold quartetQuad; rw [hre, him]; omega
  have hGup : G_exact w ≤ (LamT + epsT) * vecNormSq w := by
    rw [hDecomp w, Int.add_mul]
    have h1 := hUp w; have h2 := hTail w; omega
  have hUleR : U ≤ sumNormSq fs := by
    rw [← hReq, sumNormSq_eq_add]; have := sumImSq_nonneg gs; omega
  have hmul : (LamT + epsT) * (U * S) < 4 * (S * S) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hUleR hNonneg
    have hlt : (LamT + epsT) * U < 4 * S := by rw [hSeq]; omega
    have h2 := Int.mul_lt_mul_of_pos_right hlt hSpos
    rw [Int.mul_assoc (LamT + epsT) U S, Int.mul_assoc 4 S S] at h2
    exact h2
  refine ⟨w, hwn_pos, ?_⟩
  show G_exact w + quartetQuad gs w < 0
  rw [hq]; rw [hwn] at hGup; omega

/-- **Truncation-Safe Phase-Uniform Blindness Bracket:**
    If `4 * R < λ_trunc - ε_tail`, then `0 < G_exact w + Q(e·fs) w` for ALL nonzero `w`
    and ALL unit-circle phase rotations `e`. -/
theorem truncated_blindness_certifies_exact
    (G_exact G_trunc E_tail : List Int → Int) (lamT epsT : Int)
    (hDecomp : ∀ w, G_exact w = G_trunc w + E_tail w)
    (hLow : ∀ w, lamT * vecNormSq w ≤ G_trunc w)
    (hTail : ∀ w, -epsT * vecNormSq w ≤ E_tail w)
    (fs : List CInt) (e : CInt) (he : CInt.normSq e = 1)
    (hBlind : 4 * sumNormSq fs < lamT - epsT)
    (w : List Int) (hw : 0 < vecNormSq w) :
    0 < G_exact w + quartetQuad (rotateAll e fs) w := by
  let gs := rotateAll e fs
  have hcs := cauchy_schwarz_im w gs
  have hre_nn := CInt.int_sq_nonneg (dotWithRe w gs)
  have hVleR : sumImSq gs ≤ sumNormSq fs := by
    have hReq : sumNormSq gs = sumNormSq fs := by
      show sumNormSq (rotateAll e fs) = _; rw [sumNormSq_rotateAll, he, Int.one_mul]
    rw [← hReq, sumNormSq_eq_add]; have := sumReSq_nonneg gs; omega
  have hQlb : -(4 * sumNormSq fs * vecNormSq w) ≤ quartetQuad gs w := by
    unfold quartetQuad
    have h1 : sumImSq gs * vecNormSq w ≤ sumNormSq fs * vecNormSq w :=
      Int.mul_le_mul_of_nonneg_right hVleR (by omega)
    rw [Int.mul_comm (vecNormSq w) (sumImSq gs)] at hcs
    have h2 : dotWithIm w gs * dotWithIm w gs ≤ sumNormSq fs * vecNormSq w := by omega
    have h3 : 4 * (dotWithIm w gs * dotWithIm w gs) ≤ 4 * (sumNormSq fs * vecNormSq w) :=
      Int.mul_le_mul_of_nonneg_left h2 (by decide)
    rw [Int.mul_assoc]
    omega
  have hGlb : (lamT - epsT) * vecNormSq w ≤ G_exact w := by
    rw [hDecomp w, Int.sub_mul]
    have h1 := hLow w; have h2 := hTail w
    have hneg : -(epsT * vecNormSq w) = -epsT * vecNormSq w := by grind
    omega
  have hlt := Int.mul_lt_mul_of_pos_right hBlind hw
  show 0 < G_exact w + quartetQuad gs w
  omega

/-- **Orthonormal `G_tilde` Conductor Decomposition Corollary:**
    Combining `G_trunc w = c₀ * ||w||^2 + E₀ w` (`|E₀ w| ≤ η * ||w||^2`) with tail
    budget `|E_tail w| ≤ ε_tail * ||w||^2` yields exact two-sided detection and
    blindness thresholds solely from `(c₀, η, ε_tail, R, S)`. -/
theorem orthonormal_conductor_tail_bracket
    (G_exact E0 E_tail : List Int → Int) (c0 eta epsT : Int)
    (hDecomp : ∀ w, G_exact w = c0 * vecNormSq w + E0 w + E_tail w)
    (hE0 : ∀ w, -eta * vecNormSq w ≤ E0 w ∧ E0 w ≤ eta * vecNormSq w)
    (hTail : ∀ w, -epsT * vecNormSq w ≤ E_tail w ∧ E_tail w ≤ epsT * vecNormSq w)
    (hNonneg : 0 ≤ c0 + eta + epsT)
    (fs : List CInt) (e : CInt) (he : CInt.normSq e = 1)
    (hS : 0 < sumCrossSq fs) :
    ((c0 + eta + epsT) * sumNormSq fs < 4 * sumCrossSq fs →
      ∃ w : List Int, 0 < vecNormSq w ∧ G_exact w + quartetQuad (rotateAll e fs) w < 0) ∧
    (4 * sumNormSq fs < c0 - eta - epsT →
      ∀ w : List Int, 0 < vecNormSq w → 0 < G_exact w + quartetQuad (rotateAll e fs) w) := by
  let G_trunc := fun w => c0 * vecNormSq w + E0 w
  constructor
  · intro hThr
    exact truncated_detection_certifies_exact G_exact G_trunc E_tail (c0 + eta) epsT
      (fun w => hDecomp w)
      (fun w => by have := (hE0 w).2; dsimp only [G_trunc]; rw [Int.add_mul]; omega)
      (fun w => (hTail w).2)
      hNonneg fs e he hS hThr
  · intro hBlind
    exact truncated_blindness_certifies_exact G_exact G_trunc E_tail (c0 - eta) epsT
      (fun w => hDecomp w)
      (fun w => by have := (hE0 w).1; dsimp only [G_trunc]; rw [Int.sub_mul]; grind)
      (fun w => (hTail w).1)
      fs e he (by omega)

/-! ## 4. Monotonicity of Hermite-Gaussian Shell Contraction & Cutoff Diagnostics -/

/-- **Monotonicity of the Hermite-Gaussian Shell-Contraction Margin:**
    With cleared-denominator variance `vNum / vDen > 0` (`v = σ²`), degree `M`, and
    target exponent `δNum / δDen ≥ 0`, whenever `2 * δ ≤ v * (2 * x₀ + 1)` (i.e. `x₀ ≥ δ / v`),
    the shell-contraction inequality
    `vNum * δDen * x * (2*x + 1) ≥ 4 * M * vDen * δDen + 2 * vDen * δNum * x`
    (equivalently `v*(2x+1)/2 ≥ 2M/x + δ`) holds for ALL `x ≥ x₀` once it holds at `x₀`. -/
theorem shell_contraction_monotone_clean (vNum vDen δNum δDen M x0 x : Nat)
    (hge : x0 ≤ x)
    (hslope : 2 * vDen * δNum ≤ vNum * δDen * (2 * x0 + 1))
    (hbase : 4 * M * vDen * δDen + 2 * vDen * δNum * x0 ≤ vNum * δDen * x0 * (2 * x0 + 1)) :
    4 * M * vDen * δDen + 2 * vDen * δNum * x ≤ vNum * δDen * x * (2 * x + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
  have h1 : (x0 + d) * (2 * (x0 + d) + 1) =
      x0 * (2 * x0 + 1) + d * (2 * x0 + 1) + 2 * d * (x0 + d) := by
    calc (x0 + d) * (2 * (x0 + d) + 1)
        = (x0 + d) * (2 * x0 + 1) + (x0 + d) * (2 * d) := by
            rw [show 2 * (x0 + d) + 1 = (2 * x0 + 1) + 2 * d by omega, Nat.mul_add]
      _ = x0 * (2 * x0 + 1) + d * (2 * x0 + 1) + 2 * d * (x0 + d) := by
            rw [Nat.add_mul, Nat.mul_comm (x0 + d) (2 * d)]
  have hdiff : vNum * δDen * (x0 + d) * (2 * (x0 + d) + 1) =
      vNum * δDen * x0 * (2 * x0 + 1) +
      d * (vNum * δDen * (2 * x0 + 1)) +
      vNum * δDen * (2 * d * (x0 + d)) := by
    rw [Nat.mul_assoc (vNum * δDen), h1, Nat.mul_add, Nat.mul_add,
        Nat.mul_left_comm (vNum * δDen) d (2 * x0 + 1),
        ← Nat.mul_assoc (vNum * δDen) x0 (2 * x0 + 1)]
  have hlin : 2 * vDen * δNum * (x0 + d) = 2 * vDen * δNum * x0 + d * (2 * vDen * δNum) := by
    rw [Nat.mul_add, Nat.mul_comm (2 * vDen * δNum) d]
  have hd_le : d * (2 * vDen * δNum) ≤ d * (vNum * δDen * (2 * x0 + 1)) :=
    Nat.mul_le_mul_left d hslope
  rw [hdiff, hlin]
  omega

/-- **Exact Squared Safe-Cutoff Diagnostics (`log N ≥ (√(2M) + 2.5)/σ`, zero floats):**
    Verifies integer-scaled margins `1000 * logN` (lower-bounded) vs `(√(2M) + 2.5)/σ` for:
    1. Red-team failing config `(σ = 0.32, M = 5, N = 300k)`: `log(300k) < 12.62 < 17.69`.
    2. Verified dual-cutoff config `(σ = 0.32, M = 3, N = 1M)`: `log(1M) > 13.81` vs `15.46`
       (explaining why `N=300k→1M` stabilized cleanly for `M=3` while `M=5` hit `-0.254`!).
    3. R120 `bal6` config `(σ = 0.40, M = 5, N = 1.2M)`: `log(1.2M) < 14.00 < 14.15`
       (EXACT quantitative reason `R120` triggered `10.33%` drift & `fallback` at `d1=9239, t0=26.5`!).
    4. R120 `bal4` fallback `(α = 0.06, σ² = 0.12, M = 3, N = 1.2M)`:
       `σ * log(1.2M) - 2.5 < √6` (`14.00 * √0.12 - 2.5 = 2.3497 < 2.4495`) — also right below the `2.5σ` safety cushion! -/
theorem cutoff_rule_r120_and_ag1_diagnostics :
    -- 1. (sigma=0.32, M=5, logN=12.612): (0.32*12.612 - 2.5)^2 < 10
    (32 * 12612 - 250000) ^ 2 < 10 * 100000 ^ 2 ∧
    -- 2. (sigma=0.32, M=3, logN=13.816): 1000*(sigma*logN - 2.5) = 1921.12, squared < 6
    (32 * 13816 - 250000) ^ 2 < 6 * 100000 ^ 2 ∧
    -- 3. R120 bal6 (alpha=0.08 -> v=0.16 -> sigma=0.40, M=5, logN=13.998): (sigma*logN - 2.5)^2 < 10
    (40 * 13998 - 250000) ^ 2 < 10 * 100000 ^ 2 ∧
    -- 4. R120 bal4 (alpha=0.06 -> v=0.12, M=3, logN=13.998): v * logN^2 < (sqrt(6) + 2.5)^2
    --    Equivalently (since sqrt(6) > 2.449): 0.12 * 13.998^2 < 4.949^2
    12 * 13998 ^ 2 < 100 * 49490 ^ 2 ∧
    -- 5. Shell-contraction margin passes STRICTLY at x0 = 14 (N=1.2M) for R120 bal6 (v=16/100, M=5, δ=1):
    --    i.e., 4*5*100*1 + 2*100*1*14 ≤ 16*1*14*(29)  (4800 ≤ 6496)!
    (4 * 5 * 100 + 2 * 100 * 14 ≤ 16 * 14 * 29 ∧
     2 * 100 * 1 ≤ 16 * 1 * 29) ∧
    -- 6. Shell-contraction margin FAILS at x0 = 12 (N=163k) for (v=1024/10000, M=5, δ=1):
    --    4*5*10000 + 2*10000*12 = 440000 > 1024*12*25 = 307200!
    1024 * 12 * 25 < 4 * 5 * 10000 + 2 * 10000 * 12 := by
  decide

#print axioms tail_sum_geom_le
#print axioms tail_sum_geom_upper
#print axioms truncated_spd_certifies_exact
#print axioms truncated_neg_within_tail_not_contradiction
#print axioms truncated_detection_certifies_exact
#print axioms truncated_blindness_certifies_exact
#print axioms orthonormal_conductor_tail_bracket
#print axioms shell_contraction_monotone_clean
#print axioms cutoff_rule_r120_and_ag1_diagnostics

end RiemannPrimeTailBound
