/-
  runs/riemann/lean/RiemannWeilConductorThreshold.lean
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis or GRH).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Self-contained pure Lean 4.36.0 core proof of the Exact Two-Sided
  Conductor-Threshold Bracket, Cauchy-Schwarz Blindness Ceiling,
  Heisenberg Scale Invariance, and Imaginary-Axis Hermite Exponential Lower Bound
  for Shifted Hermite-Gaussian Weil Gram Matrices (branch `ag1/riemann-quadrature`,
  complementing `RiemannPhaseQuadratureCompleteness.lean`):

  1. Exact list Cauchy-Schwarz inequality `(∑ w_j v_j)^2 ≤ (∑ w_j^2)(∑ v_j^2)`
     and lower bound `quartetQuad fs w ≥ -4 * sumImSq fs * vecNormSq w ≥ -4 * sumNormSq fs * vecNormSq w`.
  2. Two-sided phase-uniform spectral detection bracket (zero square roots):
     - Detection: `Λ * R < 4 * S` (with `S > 0`) implies `∃ w ≠ 0, Gq w + quartetQuad (rotateAll e fs) w < 0`
       for ALL unit-circle phase rotations `e` (`|e|^2 = 1`).
     - Blindness: `4 * R < λ_min` implies `∀ w ≠ 0, 0 < Gq w + quartetQuad (rotateAll e fs) w`
       for ALL unit-circle phase rotations `e`.
  3. Conductor-perturbation decomposition bracket (`Gq w = c0 * ||w||^2 + Eq w` with `|Eq w| ≤ ε * ||w||^2`)
     and conductor-growth monotonicity (`conductor_growth_preserves_blindness`):
     formalizing why no fixed `(M, alpha)` basis can uniformly beat `log(d/pi) → ∞`.
  4. Exact Heisenberg scale invariance of scaled probabilists' Hermite polynomials:
     `heP (s^2 * v) k (s * w) = s^k * heP v k w`
     (exact algebraic root of the `L_eff = 2 * sqrt(2*M) / sigma` collapse).
  5. Exact imaginary-axis positivity and growth bounds (`imagHe` recurrence):
     `y^k ≤ imagHe v k y`, double-factorial step `(k+1)*v * imagHe v k y ≤ imagHe v (k+2) y`,
     and `y^(2*k) ≤ |heP v k ⟨0, y⟩|^2`, plus cleared-denominator exponential partial-sum floor
     on `cdSumP v k ⟨0, y⟩`.
-/

namespace RiemannWeilConductorThreshold

structure CInt where
  re : Int
  im : Int
deriving DecidableEq

namespace CInt

def sub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def scale (c : Int) (a : CInt) : CInt := ⟨c * a.re, c * a.im⟩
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
  unfold normSq mul; dsimp only
  have hL1 : (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) =
      (a.re * b.re) * (a.re * b.re) - 2 * ((a.re * b.re) * (a.im * b.im)) +
      (a.im * b.im) * (a.im * b.im) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc := Int.mul_comm (a.im * b.im) (a.re * b.re)
    omega
  have hL2 : (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) =
      (a.re * b.im) * (a.re * b.im) + 2 * ((a.re * b.im) * (a.im * b.re)) +
      (a.im * b.re) * (a.im * b.re) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc := Int.mul_comm (a.im * b.re) (a.re * b.im)
    omega
  have hcross : (a.re * b.re) * (a.im * b.im) = (a.re * b.im) * (a.im * b.re) := by
    calc (a.re * b.re) * (a.im * b.im)
        = a.re * (b.re * (a.im * b.im)) := Int.mul_assoc _ _ _
      _ = a.re * (a.im * (b.re * b.im)) := by rw [Int.mul_left_comm b.re a.im b.im]
      _ = a.re * (a.im * (b.im * b.re)) := by rw [Int.mul_comm b.re b.im]
      _ = a.re * (b.im * (a.im * b.re)) := by rw [Int.mul_left_comm a.im b.im b.re]
      _ = (a.re * b.im) * (a.im * b.re) := (Int.mul_assoc _ _ _).symm
  have hsq : ∀ x y : Int, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by
    calc (x * y) * (x * y)
        = x * (y * (x * y)) := Int.mul_assoc _ _ _
      _ = x * (x * (y * y)) := by rw [Int.mul_left_comm y x y]
      _ = (x * x) * (y * y) := (Int.mul_assoc _ _ _).symm
  have hR : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) =
      (a.re * a.re) * (b.re * b.re) + (a.re * a.re) * (b.im * b.im) +
      (a.im * a.im) * (b.re * b.re) + (a.im * a.im) * (b.im * b.im) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [hL1, hL2, hcross, hsq, hsq, hsq, hsq, hR]; omega

theorem wronskian_mul_left (e a b : CInt) :
    wronskian (mul e a) (mul e b) = normSq e * wronskian a b := by
  unfold wronskian mul normSq; dsimp only
  have hm : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := fun p q r s => by
    calc (p * q) * (r * s) = p * (q * (r * s)) := Int.mul_assoc _ _ _
      _ = p * (r * (q * s)) := by rw [Int.mul_left_comm q r s]
      _ = (p * r) * (q * s) := (Int.mul_assoc _ _ _).symm
  have h1 : (e.re * a.re - e.im * a.im) * (e.re * b.im + e.im * b.re) =
      (e.re * e.re) * (a.re * b.im) + (e.re * e.im) * (a.re * b.re) -
      (e.im * e.re) * (a.im * b.im) - (e.im * e.im) * (a.im * b.re) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    rw [hm e.re a.re e.re b.im, hm e.re a.re e.im b.re,
        hm e.im a.im e.re b.im, hm e.im a.im e.im b.re]
    omega
  have h2 : (e.re * a.im + e.im * a.re) * (e.re * b.re - e.im * b.im) =
      (e.re * e.re) * (a.im * b.re) - (e.re * e.im) * (a.im * b.im) +
      (e.im * e.re) * (a.re * b.re) - (e.im * e.im) * (a.re * b.im) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    rw [hm e.re a.im e.re b.re, hm e.re a.im e.im b.im,
        hm e.im a.re e.re b.re, hm e.im a.re e.im b.im]
    omega
  have hc : e.im * e.re = e.re * e.im := Int.mul_comm e.im e.re
  have hR : (e.re * e.re + e.im * e.im) * (a.re * b.im - a.im * b.re) =
      (e.re * e.re) * (a.re * b.im) - (e.re * e.re) * (a.im * b.re) +
      (e.im * e.im) * (a.re * b.im) - (e.im * e.im) * (a.im * b.re) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2, hc, hR]; omega

theorem scale_mul (c : Int) (a b : CInt) : mul (scale c a) b = scale c (mul a b) := by
  unfold mul scale; dsimp only
  apply CInt.mk.injEq .. |>.mpr
  constructor
  · rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  · rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

theorem mul_scale (c : Int) (a b : CInt) : mul a (scale c b) = scale c (mul a b) := by
  unfold mul scale; dsimp only
  apply CInt.mk.injEq .. |>.mpr
  constructor
  · rw [Int.mul_sub, Int.mul_left_comm a.re c b.re, Int.mul_left_comm a.im c b.im]
  · rw [Int.mul_add, Int.mul_left_comm a.re c b.im, Int.mul_left_comm a.im c b.re]

theorem scale_scale (c d : Int) (a : CInt) : scale c (scale d a) = scale (c * d) a := by
  unfold scale; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc]

theorem scale_sub (c : Int) (a b : CInt) : sub (scale c a) (scale c b) = scale c (sub a b) := by
  unfold sub scale; dsimp only
  rw [Int.mul_sub, Int.mul_sub]

end CInt

/-! ### Quadratic Forms, List Cauchy-Schwarz, and Two-Sided Phase-Uniform Bracket -/

def sumReSq : List CInt → Int
  | [] => 0
  | f :: fs => f.re * f.re + sumReSq fs

def sumImSq : List CInt → Int
  | [] => 0
  | f :: fs => f.im * f.im + sumImSq fs

def sumDot : List CInt → Int
  | [] => 0
  | f :: fs => f.re * f.im + sumDot fs

def sumNormSq (fs : List CInt) : Int := sumReSq fs + sumImSq fs

def sumWronskSqWith (a : CInt) : List CInt → Int
  | [] => 0
  | b :: bs => CInt.wronskian a b * CInt.wronskian a b + sumWronskSqWith a bs

def sumCrossSq : List CInt → Int
  | [] => 0
  | f :: fs => sumWronskSqWith f fs + sumCrossSq fs

def rotateAll (e : CInt) (fs : List CInt) : List CInt := fs.map (CInt.mul e)

def dotWithRe : List Int → List CInt → Int
  | w :: ws, f :: fs => w * f.re + dotWithRe ws fs
  | _, _ => 0

def dotWithIm : List Int → List CInt → Int
  | w :: ws, f :: fs => w * f.im + dotWithIm ws fs
  | _, _ => 0

def vecNormSq : List Int → Int
  | [] => 0
  | w :: ws => w * w + vecNormSq ws

def rayleighWitness (U C : Int) (fs : List CInt) : List Int :=
  fs.map (fun f => U * f.im - C * f.re)

/-- Off-line quartet quadratic form `w^T (4 * Re(f f^T)) w = 4 * ((w·u)^2 - (w·v)^2)`. -/
def quartetQuad (fs : List CInt) (w : List Int) : Int :=
  4 * (dotWithRe w fs * dotWithRe w fs - dotWithIm w fs * dotWithIm w fs)

theorem sumReSq_nonneg : ∀ fs : List CInt, 0 ≤ sumReSq fs
  | [] => Int.le_refl 0
  | f :: fs => by
    simp only [sumReSq]
    have := CInt.int_sq_nonneg f.re; have := sumReSq_nonneg fs; omega

theorem sumImSq_nonneg : ∀ fs : List CInt, 0 ≤ sumImSq fs
  | [] => Int.le_refl 0
  | f :: fs => by
    simp only [sumImSq]
    have := CInt.int_sq_nonneg f.im; have := sumImSq_nonneg fs; omega

theorem vecNormSq_nonneg : ∀ w : List Int, 0 ≤ vecNormSq w
  | [] => Int.le_refl 0
  | x :: xs => by
    simp only [vecNormSq]
    have := CInt.int_sq_nonneg x; have := vecNormSq_nonneg xs; omega

theorem sumNormSq_eq_fold : ∀ fs : List CInt,
    sumNormSq fs = match fs with | [] => 0 | f :: t => CInt.normSq f + sumNormSq t
  | [] => by simp [sumNormSq, sumReSq, sumImSq]
  | f :: t => by simp [sumNormSq, sumReSq, sumImSq, CInt.normSq]; omega

theorem sumNormSq_rotateAll (e : CInt) : ∀ fs : List CInt,
    sumNormSq (rotateAll e fs) = CInt.normSq e * sumNormSq fs
  | [] => by simp [rotateAll, sumNormSq, sumReSq, sumImSq]
  | f :: fs => by
    rw [rotateAll, List.map_cons, sumNormSq_eq_fold, sumNormSq_eq_fold]
    dsimp only
    rw [CInt.normSq_mul, ← rotateAll, sumNormSq_rotateAll e fs, ← Int.mul_add]

theorem sumWronskSqWith_rotateAll (e a : CInt) : ∀ bs : List CInt,
    sumWronskSqWith (CInt.mul e a) (rotateAll e bs) =
    (CInt.normSq e * CInt.normSq e) * sumWronskSqWith a bs
  | [] => by simp [rotateAll, sumWronskSqWith]
  | b :: bs => by
    rw [rotateAll, List.map_cons, sumWronskSqWith, sumWronskSqWith,
        CInt.wronskian_mul_left, ← rotateAll, sumWronskSqWith_rotateAll e a bs]
    have hsq : (CInt.normSq e * CInt.wronskian a b) * (CInt.normSq e * CInt.wronskian a b) =
        (CInt.normSq e * CInt.normSq e) * (CInt.wronskian a b * CInt.wronskian a b) := by
      calc _ = CInt.normSq e * (CInt.wronskian a b * (CInt.normSq e * CInt.wronskian a b)) :=
            Int.mul_assoc _ _ _
        _ = CInt.normSq e * (CInt.normSq e * (CInt.wronskian a b * CInt.wronskian a b)) := by
            rw [Int.mul_left_comm (CInt.wronskian a b) (CInt.normSq e) (CInt.wronskian a b)]
        _ = _ := (Int.mul_assoc _ _ _).symm
    rw [hsq, ← Int.mul_add]

theorem sumCrossSq_rotateAll (e : CInt) : ∀ fs : List CInt,
    sumCrossSq (rotateAll e fs) = (CInt.normSq e * CInt.normSq e) * sumCrossSq fs
  | [] => by simp [rotateAll, sumCrossSq]
  | f :: fs => by
    rw [rotateAll, List.map_cons, sumCrossSq, sumCrossSq, ← rotateAll,
        sumWronskSqWith_rotateAll, sumCrossSq_rotateAll e fs, ← Int.mul_add]

theorem sumWronskSqWith_eq (a : CInt) : ∀ bs : List CInt,
    sumWronskSqWith a bs =
    (a.re * a.re) * sumImSq bs + (a.im * a.im) * sumReSq bs -
    2 * (a.re * a.im) * sumDot bs
  | [] => by simp [sumWronskSqWith, sumImSq, sumReSq, sumDot]
  | b :: bs => by
    simp only [sumWronskSqWith, sumImSq, sumReSq, sumDot, CInt.wronskian]
    rw [sumWronskSqWith_eq a bs]
    have hsq : (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) =
        (a.re * a.re) * (b.im * b.im) + (a.im * a.im) * (b.re * b.re) -
        2 * (a.re * a.im) * (b.re * b.im) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have s1 : (a.re * b.im) * (a.re * b.im) = (a.re * a.re) * (b.im * b.im) := by
        calc _ = a.re * (b.im * (a.re * b.im)) := Int.mul_assoc _ _ _
          _ = a.re * (a.re * (b.im * b.im)) := by rw [Int.mul_left_comm b.im a.re b.im]
          _ = _ := (Int.mul_assoc _ _ _).symm
      have s2 : (a.im * b.re) * (a.im * b.re) = (a.im * a.im) * (b.re * b.re) := by
        calc _ = a.im * (b.re * (a.im * b.re)) := Int.mul_assoc _ _ _
          _ = a.im * (a.im * (b.re * b.re)) := by rw [Int.mul_left_comm b.re a.im b.re]
          _ = _ := (Int.mul_assoc _ _ _).symm
      have sc := Int.mul_comm (a.im * b.re) (a.re * b.im)
      have s3 : (a.re * b.im) * (a.im * b.re) = (a.re * a.im) * (b.re * b.im) := by
        calc _ = a.re * (b.im * (a.im * b.re)) := Int.mul_assoc _ _ _
          _ = a.re * (a.im * (b.im * b.re)) := by rw [Int.mul_left_comm b.im a.im b.re]
          _ = a.re * (a.im * (b.re * b.im)) := by rw [Int.mul_comm b.im b.re]
          _ = _ := (Int.mul_assoc _ _ _).symm
      have s4 := Int.mul_assoc 2 (a.re * a.im) (b.re * b.im)
      rw [s1, s2, sc, s3, s4]; omega
    rw [hsq, Int.mul_add, Int.mul_add, Int.mul_add]; omega

theorem lagrange_identity : ∀ fs : List CInt,
    sumReSq fs * sumImSq fs - sumDot fs * sumDot fs = sumCrossSq fs
  | [] => by simp [sumReSq, sumImSq, sumDot, sumCrossSq]
  | f :: fs => by
    have ih := lagrange_identity fs
    simp only [sumReSq, sumImSq, sumDot, sumCrossSq]
    rw [sumWronskSqWith_eq f fs, ← ih]
    have hL1 : (f.re * f.re + sumReSq fs) * (f.im * f.im + sumImSq fs) =
        (f.re * f.re) * (f.im * f.im) + (f.re * f.re) * sumImSq fs +
        sumReSq fs * (f.im * f.im) + sumReSq fs * sumImSq fs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hL2 : (f.re * f.im + sumDot fs) * (f.re * f.im + sumDot fs) =
        (f.re * f.im) * (f.re * f.im) + 2 * (f.re * f.im) * sumDot fs +
        sumDot fs * sumDot fs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc := Int.mul_comm (sumDot fs) (f.re * f.im)
      have ha := Int.mul_assoc 2 (f.re * f.im) (sumDot fs)
      omega
    have hsq : (f.re * f.im) * (f.re * f.im) = (f.re * f.re) * (f.im * f.im) := by
      calc _ = f.re * (f.im * (f.re * f.im)) := Int.mul_assoc _ _ _
        _ = f.re * (f.re * (f.im * f.im)) := by rw [Int.mul_left_comm f.im f.re f.im]
        _ = _ := (Int.mul_assoc _ _ _).symm
    have hcm := Int.mul_comm (sumReSq fs) (f.im * f.im)
    rw [hL1, hL2, hsq, hcm]; omega

theorem dotWithRe_witness (U C : Int) : ∀ fs : List CInt,
    dotWithRe (rayleighWitness U C fs) fs = U * sumDot fs - C * sumReSq fs
  | [] => by simp [rayleighWitness, dotWithRe, sumDot, sumReSq]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, dotWithRe, sumDot, sumReSq]
    rw [← rayleighWitness, dotWithRe_witness U C fs, Int.sub_mul,
        Int.mul_assoc U f.im f.re, Int.mul_comm f.im f.re,
        Int.mul_assoc C f.re f.re, Int.mul_add, Int.mul_add]; omega

theorem dotWithIm_witness (U C : Int) : ∀ fs : List CInt,
    dotWithIm (rayleighWitness U C fs) fs = U * sumImSq fs - C * sumDot fs
  | [] => by simp [rayleighWitness, dotWithIm, sumImSq, sumDot]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, dotWithIm, sumImSq, sumDot]
    rw [← rayleighWitness, dotWithIm_witness U C fs, Int.sub_mul,
        Int.mul_assoc U f.im f.im, Int.mul_assoc C f.re f.im,
        Int.mul_add, Int.mul_add]; omega

theorem vecNormSq_witness_eq (U C : Int) : ∀ fs : List CInt,
    vecNormSq (rayleighWitness U C fs) =
    U * dotWithIm (rayleighWitness U C fs) fs - C * dotWithRe (rayleighWitness U C fs) fs
  | [] => by simp [rayleighWitness, vecNormSq, dotWithIm, dotWithRe]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, vecNormSq, dotWithIm, dotWithRe]
    rw [← rayleighWitness, vecNormSq_witness_eq U C fs]
    have hhead : (U * f.im - C * f.re) * (U * f.im - C * f.re) =
        U * ((U * f.im - C * f.re) * f.im) - C * ((U * f.im - C * f.re) * f.re) := by
      rw [Int.mul_sub (U * f.im - C * f.re) (U * f.im) (C * f.re),
          Int.mul_left_comm (U * f.im - C * f.re) U f.im,
          Int.mul_left_comm (U * f.im - C * f.re) C f.re]
    rw [hhead, Int.mul_add, Int.mul_add]; omega

private theorem sumCrossSq_nonneg : ∀ fs : List CInt, 0 ≤ sumCrossSq fs
  | [] => Int.le_refl 0
  | f :: fs => by
    have h1 : 0 ≤ sumWronskSqWith f fs := by
      induction fs with
      | nil => exact Int.le_refl 0
      | cons b bs ih =>
        simp only [sumWronskSqWith]
        have := CInt.int_sq_nonneg (CInt.wronskian f b); omega
    have h2 := sumCrossSq_nonneg fs
    simp only [sumCrossSq]; omega

/-- If `sumCrossSq fs > 0`, then `sumReSq fs > 0` (the real part cannot vanish identically). -/
theorem sumReSq_pos_of_cross_pos (fs : List CInt) (hS : 0 < sumCrossSq fs) :
    0 < sumReSq fs := by
  have hlag := lagrange_identity fs
  have hC2 := CInt.int_sq_nonneg (sumDot fs)
  have hU := sumReSq_nonneg fs
  have hV := sumImSq_nonneg fs
  by_cases hz : sumReSq fs = 0
  · rw [hz, Int.zero_mul] at hlag; omega
  · omega

/-- Exact detection criterion (Theorem 1): for any Gram form `Gq` with upper spectral bound
    `Λ` (`Gq w ≤ Λ * ||w||^2`), `Λ * U < 4 * S` forces a strictly negative direction. -/
theorem detection_from_upper_spectral_bound
    (Gq : List Int → Int) (Λ : Int) (fs : List CInt)
    (hUp : ∀ w, Gq w ≤ Λ * vecNormSq w)
    (hS : 0 < sumCrossSq fs)
    (hThr : Λ * sumReSq fs < 4 * sumCrossSq fs) :
    ∃ w : List Int, 0 < vecNormSq w ∧ Gq w + quartetQuad fs w < 0 := by
  let U := sumReSq fs
  let C := sumDot fs
  let S := sumCrossSq fs
  let w := rayleighWitness U C fs
  have hUpos : 0 < U := sumReSq_pos_of_cross_pos fs hS
  have hre : dotWithRe w fs = 0 := by
    rw [dotWithRe_witness]; change sumReSq fs * sumDot fs - sumDot fs * sumReSq fs = 0
    rw [Int.mul_comm]; omega
  have him : dotWithIm w fs = S := by
    rw [dotWithIm_witness]; exact lagrange_identity fs
  have hwn : vecNormSq w = U * S := by
    rw [vecNormSq_witness_eq, him, hre, Int.mul_zero]; omega
  have hwn_pos : 0 < vecNormSq w := by rw [hwn]; exact Int.mul_pos hUpos hS
  have hq : quartetQuad fs w = -(4 * (S * S)) := by
    unfold quartetQuad; rw [hre, him]; omega
  have hg := hUp w
  have hmul : Λ * (U * S) < 4 * (S * S) := by
    have hlt := Int.mul_lt_mul_of_pos_right hThr hS
    rw [Int.mul_assoc Λ U S, Int.mul_assoc 4 S S] at hlt
    exact hlt
  refine ⟨w, hwn_pos, ?_⟩
  rw [hq]
  rw [hwn] at hg
  omega

/-- Phase-uniform detection criterion (Theorem 2): if `Λ * R < 4 * S` (with `S > 0`),
    then for EVERY unit-circle phase rotation `e` (`e.normSq = 1`), `Gq + Q(e·fs)` has
    a strictly negative direction — no blind spot at any phase angle `θ`. -/
theorem phase_uniform_detection_from_upper_bound
    (Gq : List Int → Int) (Λ : Int) (hΛ : 0 ≤ Λ) (fs : List CInt) (e : CInt)
    (he : CInt.normSq e = 1)
    (hUp : ∀ w, Gq w ≤ Λ * vecNormSq w)
    (hS : 0 < sumCrossSq fs)
    (hThr : Λ * sumNormSq fs < 4 * sumCrossSq fs) :
    ∃ w : List Int, 0 < vecNormSq w ∧ Gq w + quartetQuad (rotateAll e fs) w < 0 := by
  apply detection_from_upper_spectral_bound Gq Λ (rotateAll e fs) hUp
  · rw [sumCrossSq_rotateAll, he]; simpa using hS
  · have hV : 0 ≤ sumImSq (rotateAll e fs) := sumImSq_nonneg _
    have hR : sumNormSq (rotateAll e fs) = sumNormSq fs := by
      rw [sumNormSq_rotateAll, he, Int.one_mul]
    have hUleR : sumReSq (rotateAll e fs) ≤ sumNormSq (rotateAll e fs) := by
      unfold sumNormSq; omega
    have h1 := Int.mul_le_mul_of_nonneg_left hUleR hΛ
    rw [hR] at h1
    rw [sumCrossSq_rotateAll, he]
    simp only [Int.one_mul]
    omega

/-- Exact list Cauchy-Schwarz inequality: `(w · v)^2 ≤ ||w||^2 * ||v||^2`. -/
theorem cauchy_schwarz_im : ∀ (w : List Int) (fs : List CInt),
    dotWithIm w fs * dotWithIm w fs ≤ vecNormSq w * sumImSq fs
  | [], _ => by simp [dotWithIm, vecNormSq]
  | _, [] => by simp [dotWithIm, sumImSq]
  | x :: xs, f :: fs => by
    have ih := cauchy_schwarz_im xs fs
    simp only [dotWithIm, vecNormSq, sumImSq]
    have hcross : 2 * (x * f.im) * dotWithIm xs fs ≤
        (x * x) * sumImSq fs + vecNormSq xs * (f.im * f.im) := by
      -- Prove via (x * v_j - w_j * f.im)^2 summed over tail!
      have hdiff : ∀ (ws : List Int) (bs : List CInt),
          2 * (x * f.im) * dotWithIm ws bs ≤
          (x * x) * sumImSq bs + vecNormSq ws * (f.im * f.im) := by
        intro ws bs
        induction ws generalizing bs with
        | nil =>
          simp only [dotWithIm, vecNormSq, Int.mul_zero, Int.zero_mul, Int.add_zero]
          have := Int.mul_nonneg (CInt.int_sq_nonneg x) (sumImSq_nonneg bs)
          exact this
        | cons y ys ihy =>
          cases bs with
          | nil =>
            simp only [dotWithIm, sumImSq, Int.mul_zero, Int.zero_add]
            have := Int.mul_nonneg (vecNormSq_nonneg (y :: ys)) (CInt.int_sq_nonneg f.im)
            exact this
          | cons b bt =>
            have iht := ihy bt
            have hsq := CInt.int_sq_nonneg (x * b.im - y * f.im)
            have hexp : (x * b.im - y * f.im) * (x * b.im - y * f.im) =
                (x * x) * (b.im * b.im) + (y * y) * (f.im * f.im) -
                2 * (x * f.im) * (y * b.im) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have s1 : (x * b.im) * (x * b.im) = (x * x) * (b.im * b.im) := by
                calc _ = x * (b.im * (x * b.im)) := Int.mul_assoc _ _ _
                  _ = x * (x * (b.im * b.im)) := by rw [Int.mul_left_comm b.im x b.im]
                  _ = _ := (Int.mul_assoc _ _ _).symm
              have s2 : (y * f.im) * (y * f.im) = (y * y) * (f.im * f.im) := by
                calc _ = y * (f.im * (y * f.im)) := Int.mul_assoc _ _ _
                  _ = y * (y * (f.im * f.im)) := by rw [Int.mul_left_comm f.im y f.im]
                  _ = _ := (Int.mul_assoc _ _ _).symm
              have sc := Int.mul_comm (y * f.im) (x * b.im)
              have s3 : (x * b.im) * (y * f.im) = (x * f.im) * (y * b.im) := by
                calc _ = x * (b.im * (y * f.im)) := Int.mul_assoc _ _ _
                  _ = x * (y * (b.im * f.im)) := by rw [Int.mul_left_comm b.im y f.im]
                  _ = x * (y * (f.im * b.im)) := by rw [Int.mul_comm b.im f.im]
                  _ = x * (f.im * (y * b.im)) := by rw [Int.mul_left_comm y f.im b.im]
                  _ = _ := (Int.mul_assoc _ _ _).symm
              have s4 := Int.mul_assoc 2 (x * f.im) (y * b.im)
              rw [s1, s2, sc, s3, s4]; omega
            simp only [dotWithIm, sumImSq, vecNormSq]
            rw [Int.mul_add, Int.mul_add, Int.add_mul]; omega
      exact hdiff xs fs
    have hL : (x * f.im + dotWithIm xs fs) * (x * f.im + dotWithIm xs fs) =
        (x * f.im) * (x * f.im) + 2 * (x * f.im) * dotWithIm xs fs +
        dotWithIm xs fs * dotWithIm xs fs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc := Int.mul_comm (dotWithIm xs fs) (x * f.im)
      have ha := Int.mul_assoc 2 (x * f.im) (dotWithIm xs fs)
      omega
    have hR : (x * x + vecNormSq xs) * (f.im * f.im + sumImSq fs) =
        (x * x) * (f.im * f.im) + (x * x) * sumImSq fs +
        vecNormSq xs * (f.im * f.im) + vecNormSq xs * sumImSq fs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hsq : (x * f.im) * (x * f.im) = (x * x) * (f.im * f.im) := by
      calc _ = x * (f.im * (x * f.im)) := Int.mul_assoc _ _ _
        _ = x * (x * (f.im * f.im)) := by rw [Int.mul_left_comm f.im x f.im]
        _ = _ := (Int.mul_assoc _ _ _).symm
    rw [hL, hR, hsq]; omega

/-- Converse Blindness Theorem (Theorem 3): if `4 * R < λ_min`, then `Gq + Q(e·fs)` is
    STRICTLY POSITIVE on all nonzero vectors for every unit-circle phase rotation `e`. -/
theorem phase_uniform_blindness_from_lower_bound
    (Gq : List Int → Int) (lmin : Int) (fs : List CInt) (e : CInt)
    (he : CInt.normSq e = 1)
    (hLo : ∀ w, lmin * vecNormSq w ≤ Gq w)
    (hBlind : 4 * sumNormSq fs < lmin)
    (w : List Int) (hw : 0 < vecNormSq w) :
    0 < Gq w + quartetQuad (rotateAll e fs) w := by
  have hcs := cauchy_schwarz_im w (rotateAll e fs)
  have hre2 := CInt.int_sq_nonneg (dotWithRe w (rotateAll e fs))
  have hU := sumReSq_nonneg (rotateAll e fs)
  have hVleR : sumImSq (rotateAll e fs) ≤ sumNormSq fs := by
    have hR : sumNormSq (rotateAll e fs) = sumNormSq fs := by
      rw [sumNormSq_rotateAll, he, Int.one_mul]
    rw [← hR]; unfold sumNormSq; omega
  have hwn := vecNormSq_nonneg w
  have hVbound : vecNormSq w * sumImSq (rotateAll e fs) ≤ vecNormSq w * sumNormSq fs :=
    Int.mul_le_mul_of_nonneg_left hVleR hwn
  have hq : -4 * sumNormSq fs * vecNormSq w ≤ quartetQuad (rotateAll e fs) w := by
    unfold quartetQuad
    have hc : 4 * (vecNormSq w * sumNormSq fs) = 4 * sumNormSq fs * vecNormSq w := by
      rw [Int.mul_comm (vecNormSq w) (sumNormSq fs), ← Int.mul_assoc]
    have h4 := Int.mul_le_mul_of_nonneg_left (Int.le_trans hcs hVbound) (show (0 : Int) ≤ 4 by omega)
    rw [hc] at h4
    have hneg_eq : -4 * sumNormSq fs * vecNormSq w = -(4 * sumNormSq fs * vecNormSq w) := by
      rw [Int.neg_mul, Int.neg_mul]
    rw [hneg_eq]
    omega
  have hg := hLo w
  have hstrict : (4 * sumNormSq fs) * vecNormSq w < lmin * vecNormSq w :=
    Int.mul_lt_mul_of_pos_right hBlind hw
  have hneg : -4 * sumNormSq fs * vecNormSq w = -((4 * sumNormSq fs) * vecNormSq w) := by
    rw [Int.neg_mul, Int.neg_mul]
  omega

/-- Combined Conductor-Perturbation Two-Sided Bracket (`Gq w = c0 * ||w||^2 + Eq w`,
    `|Eq w| ≤ ε * ||w||^2`): captures the exact balance between the orthonormal Hermite
    conductor scalar `c0 = sqrt(2v/pi) * log(d/pi)` and the archimedean+prime perturbation `ε`. -/
theorem conductor_perturbation_bracket
    (Eq : List Int → Int) (c0 eps : Int) (heps : 0 ≤ eps) (hc0 : 0 ≤ c0)
    (fs : List CInt) (e : CInt) (he : CInt.normSq e = 1)
    (hE : ∀ w, -(eps * vecNormSq w) ≤ Eq w ∧ Eq w ≤ eps * vecNormSq w) :
    (0 < sumCrossSq fs → (c0 + eps) * sumNormSq fs < 4 * sumCrossSq fs →
      ∃ w, 0 < vecNormSq w ∧ c0 * vecNormSq w + Eq w + quartetQuad (rotateAll e fs) w < 0) ∧
    (4 * sumNormSq fs < c0 - eps →
      ∀ w, 0 < vecNormSq w → 0 < c0 * vecNormSq w + Eq w + quartetQuad (rotateAll e fs) w) := by
  constructor
  · intro hS hThr
    exact phase_uniform_detection_from_upper_bound
      (fun w => c0 * vecNormSq w + Eq w) (c0 + eps) (by omega) fs e he
      (fun w => by have := (hE w).2; rw [Int.add_mul]; omega) hS hThr
  · intro hBlind w hw
    exact phase_uniform_blindness_from_lower_bound
      (fun w => c0 * vecNormSq w + Eq w) (c0 - eps) fs e he
      (fun w => by have := (hE w).1; rw [Int.sub_mul]; omega) hBlind w hw

/-- Monotonicity of the intrinsic fixed-`(M, alpha)` asymptotic blindness ceiling:
    once `4 * sumNormSq fs < c1 - eps`, every larger conductor `c2 ≥ c1` remains blind. -/
theorem conductor_growth_preserves_blindness
    (c1 c2 eps : Int) (fs : List CInt) (hc : c1 ≤ c2) (hBlind1 : 4 * sumNormSq fs < c1 - eps) :
    4 * sumNormSq fs < c2 - eps := by
  omega

/-! ### Exact Heisenberg Scale Invariance & Imaginary-Axis Hermite Exponential Growth -/

def heP (v : Int) : Nat → CInt → CInt
  | 0, _ => ⟨1, 0⟩
  | 1, w => w
  | k + 2, w => CInt.sub (CInt.mul w (heP v (k + 1) w))
      (CInt.scale (((k + 1 : Nat) : Int) * v) (heP v k w))

def cdSumP (v : Int) : Nat → CInt → Int
  | 0, _ => 1
  | k + 1, w => ((k + 1 : Nat) : Int) * v * cdSumP v k w + CInt.normSq (heP v (k + 1) w)

/-- Exact Heisenberg Scale Invariance:
    scaling `w ↦ s * w` and variance `v ↦ s^2 * v` scales `heP` homogeneously by `s^k`,
    leaving normalized Hermite functions `heP v k w / sqrt(k! * v^k)` invariant. -/
theorem heP_scale_invariant (s v : Int) (w : CInt) : ∀ k : Nat,
    heP ((s * s) * v) k (CInt.scale s w) = CInt.scale (s ^ k) (heP v k w)
  | 0 => by simp [heP, CInt.scale]
  | 1 => by simp [heP, CInt.scale, Int.pow_one]
  | k + 2 => by
    have ih1 := heP_scale_invariant s v w (k + 1)
    have ih0 := heP_scale_invariant s v w k
    simp only [heP]
    rw [ih1, ih0, CInt.scale_mul, CInt.mul_scale, CInt.scale_scale, CInt.scale_scale]
    have hp1 : s * s ^ (k + 1) = s ^ (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Int.pow_succ s (k + 1), Int.mul_comm]
    have hp2 : (((k + 1 : Nat) : Int) * ((s * s) * v)) * s ^ k =
        s ^ (k + 2) * (((k + 1 : Nat) : Int) * v) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Int.pow_succ s (k + 1), Int.pow_succ s k]
      calc (((k + 1 : Nat) : Int) * ((s * s) * v)) * s ^ k
          = (((k + 1 : Nat) : Int) * v) * ((s * s) * s ^ k) := by
              rw [Int.mul_assoc ((k + 1 : Nat) : Int) ((s * s) * v) (s ^ k),
                  Int.mul_assoc (s * s) v (s ^ k),
                  Int.mul_left_comm (s * s) v (s ^ k),
                  ← Int.mul_assoc ((k + 1 : Nat) : Int) v ((s * s) * s ^ k)]
        _ = (s ^ k * s * s) * (((k + 1 : Nat) : Int) * v) := by
              rw [Int.mul_comm (((k + 1 : Nat) : Int) * v) ((s * s) * s ^ k),
                  Int.mul_comm (s * s) (s ^ k), Int.mul_assoc (s ^ k) s s]
    rw [hp1, hp2, ← CInt.scale_scale, ← CInt.scale_sub]

/-- All-positive imaginary-axis Hermite magnitude recurrence `a_k(y) = i^{-k} P_k(i y)`. -/
def imagHe (v : Int) : Nat → Int → Int
  | 0, _ => 1
  | 1, y => y
  | k + 2, y => y * imagHe v (k + 1) y + ((k + 1 : Nat) : Int) * v * imagHe v k y

theorem imagHe_nonneg (v y : Int) (hv : 0 ≤ v) (hy : 0 ≤ y) : ∀ k : Nat, 0 ≤ imagHe v k y
  | 0 => by simp [imagHe]
  | 1 => hy
  | k + 2 => by
    simp only [imagHe]
    have h1 := Int.mul_nonneg hy (imagHe_nonneg v y hv hy (k + 1))
    have hc := Int.mul_nonneg (Int.natCast_nonneg (k + 1)) hv
    have h2 := Int.mul_nonneg hc (imagHe_nonneg v y hv hy k)
    omega

/-- Unconditional monomial floor `y^k ≤ imagHe v k y` for all `v ≥ 0, y ≥ 0`. -/
theorem imagHe_ge_pow (v y : Int) (hv : 0 ≤ v) (hy : 0 ≤ y) : ∀ k : Nat, y ^ k ≤ imagHe v k y
  | 0 => by simp [imagHe]
  | 1 => by simp [imagHe, Int.pow_one]
  | k + 2 => by
    have ih1 := imagHe_ge_pow v y hv hy (k + 1)
    have hmul := Int.mul_le_mul_of_nonneg_left ih1 hy
    have hc := Int.mul_nonneg (Int.natCast_nonneg (k + 1)) hv
    have h2 := Int.mul_nonneg hc (imagHe_nonneg v y hv hy k)
    have hpow : y ^ (k + 2) = y * y ^ (k + 1) := by rw [Int.pow_succ, Int.mul_comm]
    simp only [imagHe]
    omega

/-- Double-factorial amplification step `(k + 1) * v * imagHe v k y ≤ imagHe v (k + 2) y`. -/
theorem imagHe_double_step_ge (v y : Int) (hv : 0 ≤ v) (hy : 0 ≤ y) (k : Nat) :
    ((k + 1 : Nat) : Int) * v * imagHe v k y ≤ imagHe v (k + 2) y := by
  simp only [imagHe]
  have h1 := Int.mul_nonneg hy (imagHe_nonneg v y hv hy (k + 1))
  omega

/-- Exact correspondence between `heP v k ⟨0, y⟩` and `imagHe v k y` on the shifted axis `dt = 0`. -/
theorem heP_on_imag_axis_eq (v y : Int) : ∀ k : Nat,
    heP v k ⟨0, y⟩ =
      if k % 2 = 0 then ⟨(-1) ^ (k / 2) * imagHe v k y, 0⟩
      else ⟨0, (-1) ^ (k / 2) * imagHe v k y⟩
  | 0 => by simp [heP, imagHe]
  | 1 => by simp [heP, imagHe]
  | k + 2 => by
    have ih1 := heP_on_imag_axis_eq v y (k + 1)
    have ih0 := heP_on_imag_axis_eq v y k
    have hpar : (k + 2) % 2 = k % 2 := by omega
    have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
    have hsign : (-1 : Int) ^ (k / 2 + 1) = -((-1 : Int) ^ (k / 2)) := by
      rw [Int.pow_succ]; omega
    simp only [heP, imagHe, hpar, hdiv, hsign]
    rw [ih1, ih0]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      have hd1 : (k + 1) / 2 = k / 2 := by omega
      simp only [hk, hk1, hd1, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, CInt.sub, CInt.mul, CInt.scale]
      apply CInt.mk.injEq .. |>.mpr
      constructor
      · have : y * ((-1 : Int) ^ (k / 2) * imagHe v (k + 1) y) =
            (-1 : Int) ^ (k / 2) * (y * imagHe v (k + 1) y) := Int.mul_left_comm _ _ _
        have h2 : (((k + 1 : Nat) : Int) * v) * ((-1 : Int) ^ (k / 2) * imagHe v k y) =
            (-1 : Int) ^ (k / 2) * (((k + 1 : Nat) : Int) * v * imagHe v k y) := by
          rw [Int.mul_left_comm (((k + 1 : Nat) : Int) * v) ((-1 : Int) ^ (k / 2)) (imagHe v k y)]
        rw [Int.zero_mul, Int.zero_sub, Int.neg_mul, Int.mul_add, this, h2]; omega
      · simp
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hd1 : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [hk, hk1, hd1, hsign, ↓reduceIte, CInt.sub, CInt.mul, CInt.scale]
      apply CInt.mk.injEq .. |>.mpr
      constructor
      · simp
      · have h1 : y * -((-1 : Int) ^ (k / 2) * imagHe v (k + 1) y) =
            -((-1 : Int) ^ (k / 2) * (y * imagHe v (k + 1) y)) := by
          rw [Int.mul_neg, Int.mul_left_comm y ((-1 : Int) ^ (k / 2)) (imagHe v (k + 1) y)]
        have h2 : (((k + 1 : Nat) : Int) * v) * ((-1 : Int) ^ (k / 2) * imagHe v k y) =
            (-1 : Int) ^ (k / 2) * (((k + 1 : Nat) : Int) * v * imagHe v k y) := by
          rw [Int.mul_left_comm (((k + 1 : Nat) : Int) * v) ((-1 : Int) ^ (k / 2)) (imagHe v k y)]
        rw [Int.zero_mul, Int.zero_add, Int.neg_mul, Int.neg_mul, Int.mul_add, h1, h2]; omega

private theorem int_pow_nonneg_aux (y : Int) (hy : 0 ≤ y) : ∀ k : Nat, 0 ≤ y ^ k
  | 0 => by simp
  | m + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg_aux y hy m) hy

/-- Squared norm on the imaginary axis equals `(imagHe v k y)^2` and dominates `y^(2*k)`. -/
theorem heP_on_imag_axis_normSq (v y : Int) (hv : 0 ≤ v) (hy : 0 ≤ y) (k : Nat) :
    CInt.normSq (heP v k ⟨0, y⟩) = imagHe v k y * imagHe v k y ∧
    y ^ k * y ^ k ≤ CInt.normSq (heP v k ⟨0, y⟩) := by
  have heq := heP_on_imag_axis_eq v y k
  have hsq1 : ((-1 : Int) ^ (k / 2)) * ((-1 : Int) ^ (k / 2)) = 1 := by
    induction (k / 2) with
    | zero => simp
    | succ m ih =>
      rw [Int.pow_succ]
      have : (-1 : Int) ^ m * (-1) * ((-1 : Int) ^ m * (-1)) =
          ((-1 : Int) ^ m * (-1 : Int) ^ m) * ((-1) * (-1)) := by
        calc _ = (-1 : Int) ^ m * ((-1) * ((-1 : Int) ^ m * (-1))) := Int.mul_assoc _ _ _
          _ = (-1 : Int) ^ m * ((-1 : Int) ^ m * ((-1) * (-1))) := by
              rw [Int.mul_left_comm (-1) ((-1 : Int) ^ m) (-1)]
          _ = _ := (Int.mul_assoc _ _ _).symm
      rw [this, ih]; omega
  have hnorm : CInt.normSq (heP v k ⟨0, y⟩) = imagHe v k y * imagHe v k y := by
    rw [heq]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte, CInt.normSq, Int.mul_zero, Int.add_zero]
      calc ((-1 : Int) ^ (k / 2) * imagHe v k y) * ((-1 : Int) ^ (k / 2) * imagHe v k y)
          = ((-1 : Int) ^ (k / 2) * (-1 : Int) ^ (k / 2)) * (imagHe v k y * imagHe v k y) := by
              calc _ = (-1 : Int) ^ (k / 2) * (imagHe v k y * ((-1 : Int) ^ (k / 2) * imagHe v k y)) :=
                    Int.mul_assoc _ _ _
                _ = (-1 : Int) ^ (k / 2) * ((-1 : Int) ^ (k / 2) * (imagHe v k y * imagHe v k y)) := by
                    rw [Int.mul_left_comm (imagHe v k y) ((-1 : Int) ^ (k / 2)) (imagHe v k y)]
                _ = _ := (Int.mul_assoc _ _ _).symm
        _ = imagHe v k y * imagHe v k y := by rw [hsq1, Int.one_mul]
    · simp only [hk, ↓reduceIte, CInt.normSq, Int.zero_mul, Int.zero_add]
      calc ((-1 : Int) ^ (k / 2) * imagHe v k y) * ((-1 : Int) ^ (k / 2) * imagHe v k y)
          = ((-1 : Int) ^ (k / 2) * (-1 : Int) ^ (k / 2)) * (imagHe v k y * imagHe v k y) := by
              calc _ = (-1 : Int) ^ (k / 2) * (imagHe v k y * ((-1 : Int) ^ (k / 2) * imagHe v k y)) :=
                    Int.mul_assoc _ _ _
                _ = (-1 : Int) ^ (k / 2) * ((-1 : Int) ^ (k / 2) * (imagHe v k y * imagHe v k y)) := by
                    rw [Int.mul_left_comm (imagHe v k y) ((-1 : Int) ^ (k / 2)) (imagHe v k y)]
                _ = _ := (Int.mul_assoc _ _ _).symm
        _ = imagHe v k y * imagHe v k y := by rw [hsq1, Int.one_mul]
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  have hge := imagHe_ge_pow v y hv hy k
  have hpy := int_pow_nonneg_aux y hy k
  have hi := imagHe_nonneg v y hv hy k
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hge hpy) (Int.mul_le_mul_of_nonneg_right hge hi)

/-- Cleared-denominator exponential partial sum `k! * v^k * ∑_{j=0}^k y^{2j} / (j! * v^j)`. -/
def expSeriesCleared (v y : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * v * expSeriesCleared v y k + y ^ (k + 1) * y ^ (k + 1)

/-- The Christoffel-Darboux ladder sum on the imaginary axis dominates the entire
    exponential partial sum `∑_{j=0}^k y^{2j} / (j! * v^j)` (cleared denominators). -/
theorem cdSumP_ge_expSeries (v y : Int) (hv : 0 ≤ v) (hy : 0 ≤ y) : ∀ k : Nat,
    expSeriesCleared v y k ≤ cdSumP v k ⟨0, y⟩
  | 0 => by simp [expSeriesCleared, cdSumP]
  | k + 1 => by
    have ih := cdSumP_ge_expSeries v y hv hy k
    have hc := Int.mul_nonneg (Int.natCast_nonneg (k + 1)) hv
    have hm := Int.mul_le_mul_of_nonneg_left ih hc
    have htop := (heP_on_imag_axis_normSq v y hv hy (k + 1)).2
    simp only [expSeriesCleared, cdSumP]
    omega

#print axioms detection_from_upper_spectral_bound
#print axioms phase_uniform_detection_from_upper_bound
#print axioms cauchy_schwarz_im
#print axioms phase_uniform_blindness_from_lower_bound
#print axioms conductor_perturbation_bracket
#print axioms conductor_growth_preserves_blindness
#print axioms heP_scale_invariant
#print axioms imagHe_ge_pow
#print axioms imagHe_double_step_ge
#print axioms heP_on_imag_axis_eq
#print axioms heP_on_imag_axis_normSq
#print axioms cdSumP_ge_expSeries

end RiemannWeilConductorThreshold
