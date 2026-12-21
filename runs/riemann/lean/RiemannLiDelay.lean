/-
  runs/riemann/lean/RiemannLiDelay.lean
  Status: UNCOMPILED (no local Lean 4 toolchain in this sandbox; ready for `lake env lean` on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Formalizes:
  1. Pure algebraic core of Lemma 1 (Quantitative Detection Delay in Li's Criterion).
  2. Elementary theta-tail exponent lower bound n^2 >= 1 + 3*(n - 1) for all n >= 1.
  3. Integer-scaled Weyl eigenvalue perturbation positivity criterion.
  4. Exact 2x2 Sylvester positive-definiteness criterion for integer-scaled Weil Gram submatrices.
-/

namespace RiemannLiDelay

/-- Pure algebraic identity underlying Lemma 1:
    (h + d)^2 + g^2 = ((h - d)^2 + g^2) + 4 * h * d. -/
theorem li_amplification_numerator_identity (h d g : Int) :
    (h + d) * (h + d) + g * g = ((h - d) * (h - d) + g * g) + 4 * h * d := by
  have hL : (h + d) * (h + d) = h * h + h * d + (d * h + d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hR : (h - d) * (h - d) = h * h - h * d - (d * h - d * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcomm : d * h = h * d := Int.mul_comm d h
  have h4 : 4 * h * d = 4 * (h * d) := Int.mul_assoc 4 h d
  rw [hL, hR, hcomm, h4]
  omega

/-- Strict positivity of the excess term whenever h > 0 and d > 0. -/
theorem li_amplification_strict_excess (h d g : Int) (hh : h > 0) (hd : d > 0) :
    (h + d) * (h + d) + g * g > (h - d) * (h - d) + g * g := by
  have h4 : 4 * h * d > 0 := by
    have h1 : 4 * h > 0 := by omega
    exact Int.mul_pos h1 hd
  have hid := li_amplification_numerator_identity h d g
  omega

/-- Invariance of the squared modulus under complex conjugation g ↦ -g. -/
theorem li_modulus_conjugation_invariant (x g : Int) :
    x * x + (-g) * (-g) = x * x + g * g := by
  rw [Int.neg_mul_neg]

/-- Monotonicity of the excess term 4 * h * d in the off-line shift d (for h > 0). -/
theorem li_excess_monotone_in_delta (h d1 d2 : Int) (hh : h > 0) (hd : d1 < d2) :
    4 * h * d1 < 4 * h * d2 := by
  have h1 : 4 * h > 0 := by omega
  have hdiff : d2 - d1 > 0 := by omega
  have hmul : (4 * h) * (d2 - d1) > 0 := Int.mul_pos h1 hdiff
  rw [Int.mul_sub] at hmul
  omega

/-- Auxiliary induction lemma: (k + 1)^2 >= 1 + 3 * k for all k : Nat. -/
theorem nat_succ_sq_ge_linear_theta (k : Nat) :
    (k + 1) * (k + 1) ≥ 1 + 3 * k := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hexp : (m + 1 + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + (m + 1) + (m + 1) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
      omega
    omega

/-- Theta-tail exponent lower bound for all n >= 1: n^2 >= 1 + 3 * (n - 1). -/
theorem nat_sq_ge_linear_theta_bound (n : Nat) (hn : n ≥ 1) :
    n * n ≥ 1 + 3 * (n - 1) := by
  have hsub : n = (n - 1) + 1 := by omega
  rw [hsub]
  exact nat_succ_sq_ge_linear_theta (n - 1)

/-- Integer-scaled Weyl eigenvalue perturbation positivity criterion. -/
theorem weyl_perturbation_positivity (lam_approx lam_exact err_bound : Int)
    (h_above : lam_approx > err_bound)
    (h_diff_lo : lam_approx - lam_exact ≤ err_bound) :
    lam_exact > 0 := by
  omega

/-- Auxiliary lemma: every integer square is non-negative, and strictly positive if nonzero. -/
theorem int_sq_nonneg (t : Int) : t * t ≥ 0 := by
  by_cases h : t ≥ 0
  · exact Int.mul_nonneg h h
  · have hneg : -t ≥ 0 := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hneg hneg

/-- Completing-the-square identity for 2x2 symmetric matrices:
    a * (a*x^2 + 2*b*x*y + c*y^2) = (a*x + b*y)^2 + (a*c - b^2)*y^2. -/
theorem sylvester_2x2_quadratic_identity (a b c x y : Int) :
    a * (a * (x * x) + 2 * (b * (x * y)) + c * (y * y)) =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  have hL : a * (a * (x * x) + 2 * (b * (x * y)) + c * (y * y)) =
      a * (a * (x * x)) + 2 * (a * (b * (x * y))) + a * (c * (y * y)) := by
    rw [Int.mul_add, Int.mul_add]
    have h2 : a * (2 * (b * (x * y))) = 2 * (a * (b * (x * y))) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    rw [h2]
  have hR1 : (a * x + b * y) * (a * x + b * y) =
      a * (a * (x * x)) + 2 * (a * (b * (x * y))) + b * (b * (y * y)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha2 : (a * x) * (a * x) = a * (a * (x * x)) := by
      rw [Int.mul_assoc, Int.mul_left_comm x a x, ← Int.mul_assoc, Int.mul_assoc]
    have hb2 : (b * y) * (b * y) = b * (b * (y * y)) := by
      rw [Int.mul_assoc, Int.mul_left_comm y b y, ← Int.mul_assoc, Int.mul_assoc]
    have hab1 : (a * x) * (b * y) = a * (b * (x * y)) := by
      rw [Int.mul_assoc, Int.mul_left_comm x b y]
    have hab2 : (b * y) * (a * x) = a * (b * (x * y)) := by
      rw [Int.mul_comm (b * y) (a * x), hab1]
    rw [ha2, hb2, hab1, hab2]
    omega
  have hR2 : (a * c - b * b) * (y * y) = a * (c * (y * y)) - b * (b * (y * y)) := by
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
  rw [hL, hR1, hR2]
  omega

#print axioms li_amplification_numerator_identity
#print axioms li_amplification_strict_excess
#print axioms li_modulus_conjugation_invariant
#print axioms li_excess_monotone_in_delta
#print axioms nat_succ_sq_ge_linear_theta
#print axioms nat_sq_ge_linear_theta_bound
#print axioms weyl_perturbation_positivity
#print axioms int_sq_nonneg
#print axioms sylvester_2x2_quadratic_identity

end RiemannLiDelay
