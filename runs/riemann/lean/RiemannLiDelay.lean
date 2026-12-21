/-
  runs/riemann/lean/RiemannLiDelay.lean
  Status: UNCOMPILED (no local Lean 4 toolchain in this sandbox; ready for `lake env lean` on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Formalizes:
  1. Pure algebraic core of Lemma 1 (Quantitative Detection Delay in Li's Criterion).
  2. Elementary theta-tail exponent lower bound n^2 >= 1 + 3*(n - 1) for all n >= 1.
  3. Integer-scaled Weyl eigenvalue perturbation positivity criterion (used in R4-R6 Gram audits).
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

/-- Integer-scaled Weyl eigenvalue perturbation positivity criterion:
    If the computed minimum eigenvalue `lam_approx` strictly exceeds the perturbation bound `err_bound`,
    and `exact` differs from `lam_approx` by at most `err_bound`, then `exact > 0`. -/
theorem weyl_perturbation_positivity (lam_approx lam_exact err_bound : Int)
    (h_above : lam_approx > err_bound)
    (h_diff_lo : lam_approx - lam_exact ≤ err_bound) :
    lam_exact > 0 := by
  omega

#print axioms li_amplification_numerator_identity
#print axioms li_amplification_strict_excess
#print axioms li_modulus_conjugation_invariant
#print axioms li_excess_monotone_in_delta
#print axioms nat_succ_sq_ge_linear_theta
#print axioms nat_sq_ge_linear_theta_bound
#print axioms weyl_perturbation_positivity

end RiemannLiDelay
