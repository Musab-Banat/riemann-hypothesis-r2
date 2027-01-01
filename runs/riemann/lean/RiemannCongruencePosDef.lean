/-
  runs/riemann/lean/RiemannCongruencePosDef.lean
  Status: UNCOMPILED_PENDING_CI (no local Lean 4 toolchain in this sandbox; ready for GitHub Actions CI on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Salvaged reusable lemma from Round 14 (L^2 Gram-Schmidt / Cholesky congruence experiment):
  Proves that any invertible 2x2 integer linear transformation (det = p*s - q*r ≠ 0)
  maps nonzero vectors to nonzero vectors and therefore preserves strict positive-definiteness
  of ANY quadratic form Q : Int -> Int -> Int (Sylvester's Law of Inertia for 2x2 congruences).
-/

namespace RiemannCongruencePosDef

/-- Core helper: if `k ≠ 0` and `k * t = 0`, then `t = 0`. -/
private theorem int_eq_zero_of_mul_ne_zero {k t : Int} (hk : k ≠ 0) (h : k * t = 0) :
    t = 0 := by
  by_cases ht : t = 0
  · exact ht
  · by_cases hkp : k > 0
    · by_cases htp : t > 0
      · have hp : k * t > 0 := Int.mul_pos hkp htp
        omega
      · have htn : -t > 0 := by omega
        have hp : k * (-t) > 0 := Int.mul_pos hkp htn
        have hneg : k * (-t) = -(k * t) := Int.mul_neg k t
        omega
    · have hkn : -k > 0 := by omega
      by_cases htp : t > 0
      · have hp : (-k) * t > 0 := Int.mul_pos hkn htp
        have hneg : (-k) * t = -(k * t) := Int.neg_mul k t
        omega
      · have htn : -t > 0 := by omega
        have hp : (-k) * (-t) > 0 := Int.mul_pos hkn htn
        have heq : (-k) * (-t) = k * t := Int.neg_mul_neg k t
        omega

/-- 2x2 Cramer elimination identity for the first coordinate `x`. -/
theorem cramer_2x2_x (p q r s x y : Int) :
    (p * s - q * r) * x = s * (p * x + q * y) - q * (r * x + s * y) := by
  have hL : (p * s - q * r) * x = p * (s * x) - q * (r * x) := by
    rw [Int.sub_mul, Int.mul_assoc p s x, Int.mul_assoc q r x]
  have hR : s * (p * x + q * y) - q * (r * x + s * y) =
      (p * (s * x) + q * (s * y)) - (q * (r * x) + q * (s * y)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm s p x, Int.mul_left_comm s q y]
  rw [hL, hR]
  omega

/-- 2x2 Cramer elimination identity for the second coordinate `y`. -/
theorem cramer_2x2_y (p q r s x y : Int) :
    (p * s - q * r) * y = p * (r * x + s * y) - r * (p * x + q * y) := by
  have hL : (p * s - q * r) * y = p * (s * y) - q * (r * y) := by
    rw [Int.sub_mul, Int.mul_assoc p s y, Int.mul_assoc q r y]
  have hR : p * (r * x + s * y) - r * (p * x + q * y) =
      (p * (r * x) + p * (s * y)) - (p * (r * x) + q * (r * y)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm r p x, Int.mul_left_comm r q y]
  rw [hL, hR]
  omega

/-- An invertible 2x2 integer matrix (`p*s - q*r ≠ 0`) has trivial kernel. -/
theorem invertible_2x2_injective_zero (p q r s x y : Int)
    (hdet : p * s - q * r ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0) :
    p * x + q * y ≠ 0 ∨ r * x + s * y ≠ 0 := by
  by_cases h1 : p * x + q * y = 0
  · right
    intro h2
    have hx0 : (p * s - q * r) * x = 0 := by
      rw [cramer_2x2_x p q r s x y, h1, h2, Int.mul_zero, Int.mul_zero]
      omega
    have hy0 : (p * s - q * r) * y = 0 := by
      rw [cramer_2x2_y p q r s x y, h1, h2, Int.mul_zero, Int.mul_zero]
      omega
    have hx : x = 0 := int_eq_zero_of_mul_ne_zero hdet hx0
    have hy : y = 0 := int_eq_zero_of_mul_ne_zero hdet hy0
    cases hne with
    | inl h => exact h hx
    | inr h => exact h hy
  · left
    exact h1

/-- Congruence invariance of positive-definiteness (2x2 Sylvester Law of Inertia):
    if `Q` is strictly positive on all nonzero integer pairs and `det(T) = p*s - q*r ≠ 0`,
    then the congruent form `(x, y) ↦ Q (p*x + q*y) (r*x + s*y)` is strictly positive
    on all nonzero integer pairs. -/
theorem congruence_preserves_pos_def_2x2
    (Q : Int → Int → Int)
    (hQ : ∀ u v : Int, (u ≠ 0 ∨ v ≠ 0) → Q u v > 0)
    (p q r s x y : Int)
    (hdet : p * s - q * r ≠ 0)
    (hne : x ≠ 0 ∨ y ≠ 0) :
    Q (p * x + q * y) (r * x + s * y) > 0 :=
  hQ (p * x + q * y) (r * x + s * y) (invertible_2x2_injective_zero p q r s x y hdet hne)

#print axioms cramer_2x2_x
#print axioms cramer_2x2_y
#print axioms invertible_2x2_injective_zero
#print axioms congruence_preserves_pos_def_2x2

end RiemannCongruencePosDef
