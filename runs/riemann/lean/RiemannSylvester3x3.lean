/-
  runs/riemann/lean/RiemannSylvester3x3.lean
  Status: UNCOMPILED_PENDING_CI (no local Lean 4 toolchain in this sandbox; ready for GitHub Actions CI on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Self-contained pure Lean 4.36.0 core proof of:
  1. `schur_3x3_quadratic_identity`: 2x2 Schur-complement / completing-the-square identity for 3x3 symmetric Gram forms.
  2. `m3_eq_a_mul_det3`: algebraic link between the Schur 2x2 determinant `m3` and `a * det3`.
  3. `sylvester_3x3_pos_def`: integer-scaled 3x3 Sylvester positive-definiteness criterion for Weil Gram submatrices.
-/

namespace RiemannSylvester3x3

/-- 2x2 symmetric quadratic form `A*y^2 + 2*B*y*z + C*z^2`. -/
def quad2 (A B C y z : Int) : Int :=
  A * (y * y) + 2 * B * (y * z) + C * (z * z)

/-- 3x3 symmetric quadratic form `a*x^2 + b*y^2 + c*z^2 + 2*d*x*y + 2*e*x*z + 2*f*y*z`. -/
def quad3 (a b c d e f x y z : Int) : Int :=
  a * (x * x) + b * (y * y) + c * (z * z) +
  2 * d * (x * y) + 2 * e * (x * z) + 2 * f * (y * z)

/-- Determinant of the 3x3 symmetric matrix `[[a, d, e], [d, b, f], [e, f, c]]`. -/
def det3 (a b c d e f : Int) : Int :=
  a * (b * c - f * f) - d * (d * c - f * e) + e * (d * f - b * e)

/-! ## Core `Int` Square & Sign Helpers -/

theorem int_sq_nonneg (t : Int) : t * t ≥ 0 := by
  by_cases h : t ≥ 0
  · exact Int.mul_nonneg h h
  · have hn : -t ≥ 0 := by omega
    have heq : (-t) * (-t) = t * t := Int.neg_mul_neg t t
    rw [← heq]
    exact Int.mul_nonneg hn hn

theorem int_sq_pos (t : Int) (ht : t ≠ 0) : t * t > 0 := by
  by_cases h : t > 0
  · exact Int.mul_pos h h
  · have hn : -t > 0 := by omega
    have heq : (-t) * (-t) = t * t := Int.neg_mul_neg t t
    rw [← heq]
    exact Int.mul_pos hn hn

private theorem int_eq_zero_of_mul_pos_eq_zero {k t : Int} (hk : k > 0) (h : k * t = 0) :
    t = 0 := by
  by_cases ht : t = 0
  · exact ht
  · by_cases hp : t > 0
    · have hpos : k * t > 0 := Int.mul_pos hk hp
      omega
    · have hn : -t > 0 := by omega
      have hpos : k * (-t) > 0 := Int.mul_pos hk hn
      have hneg : k * (-t) = -(k * t) := Int.mul_neg k t
      omega

private theorem int_pos_of_mul_pos_pos {k t : Int} (hk : k > 0) (h : k * t > 0) :
    t > 0 := by
  by_cases ht : t > 0
  · exact ht
  · by_cases hz : t = 0
    · subst hz
      have h0 : k * 0 = 0 := Int.mul_zero k
      omega
    · have hn : -t > 0 := by omega
      have hpos : k * (-t) > 0 := Int.mul_pos hk hn
      have hneg : k * (-t) = -(k * t) := Int.mul_neg k t
      omega

/-! ## Canonical Monomial Rewriting Helpers -/

private theorem mul_pair_sq (p q : Int) :
    (p * q) * (p * q) = p * (p * (q * q)) := by
  rw [Int.mul_assoc p q (p * q), Int.mul_left_comm q p q]

private theorem mul_pair_cross (p q r s : Int) :
    (p * q) * (r * s) = p * (r * (q * s)) := by
  rw [Int.mul_assoc p q (r * s), Int.mul_left_comm q r s]

private theorem mul_two_assoc (a b c : Int) :
    a * (2 * b * c) = 2 * (a * (b * c)) := by
  rw [Int.mul_assoc 2 b c, Int.mul_left_comm a 2 (b * c)]

private theorem two_mul_sub_assoc (p q c : Int) :
    2 * (p - q) * c = 2 * (p * c) - 2 * (q * c) := by
  rw [Int.mul_sub 2 p q, Int.sub_mul, Int.mul_assoc 2 p c, Int.mul_assoc 2 q c]

private theorem sq_add3 (u v w : Int) :
    (u + v + w) * (u + v + w) =
      u * u + v * v + w * w + 2 * (u * v) + 2 * (u * w) + 2 * (v * w) := by
  rw [Int.add_mul, Int.add_mul,
      Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_comm v u, Int.mul_comm w u, Int.mul_comm w v]
  omega

/-! ## 2x2 Sylvester Identity and Positive-Definiteness -/

theorem sylvester_2x2_quadratic_identity (A B C y z : Int) :
    A * quad2 A B C y z =
      (A * y + B * z) * (A * y + B * z) + (A * C - B * B) * (z * z) := by
  have hL : A * quad2 A B C y z =
      A * (A * (y * y)) + 2 * (A * (B * (y * z))) + A * (C * (z * z)) := by
    simp only [quad2, Int.mul_add, mul_two_assoc]
  have hR : (A * y + B * z) * (A * y + B * z) + (A * C - B * B) * (z * z) =
      (A * (A * (y * y)) + A * (B * (y * z)) + (A * (B * (y * z)) + B * (B * (z * z)))) +
      (A * (C * (z * z)) - B * (B * (z * z))) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_comm (B * z) (A * y),
        mul_pair_sq A y, mul_pair_sq B z, mul_pair_cross A y B z,
        Int.sub_mul, Int.mul_assoc A C (z * z), Int.mul_assoc B B (z * z)]
  rw [hL, hR]
  omega

theorem sylvester_2x2_pos_def (A B C y z : Int)
    (hA : A > 0) (hm : A * C - B * B > 0)
    (hne : y ≠ 0 ∨ z ≠ 0) :
    quad2 A B C y z > 0 := by
  have hid := sylvester_2x2_quadratic_identity A B C y z
  have hsq1 : (A * y + B * z) * (A * y + B * z) ≥ 0 := int_sq_nonneg _
  have hpos : A * quad2 A B C y z > 0 := by
    by_cases hz : z = 0
    · have hy : y ≠ 0 := by
        cases hne with
        | inl h => exact h
        | inr h => omega
      subst hz
      have hAy : A * y ≠ 0 := by
        intro h0
        exact hy (int_eq_zero_of_mul_pos_eq_zero hA h0)
      have hsq_pos : (A * y) * (A * y) > 0 := int_sq_pos (A * y) hAy
      simp only [Int.mul_zero, Int.add_zero] at hid
      omega
    · have hz2_pos : z * z > 0 := int_sq_pos z hz
      have hm_pos : (A * C - B * B) * (z * z) > 0 := Int.mul_pos hm hz2_pos
      omega
  exact int_pos_of_mul_pos_pos hA hpos

/-! ## 3x3 Schur-Complement Identity, Determinant Link, and Sylvester Theorem -/

/-- Completing-the-square / 2x2 Schur complement identity:
    `a * Q(x,y,z) = (a*x + d*y + e*z)^2 + (a*b - d^2)*y^2 + 2*(a*f - d*e)*y*z + (a*c - e^2)*z^2`. -/
theorem schur_3x3_quadratic_identity (a b c d e f x y z : Int) :
    a * quad3 a b c d e f x y z =
      (a * x + d * y + e * z) * (a * x + d * y + e * z) +
      quad2 (a * b - d * d) (a * f - d * e) (a * c - e * e) y z := by
  have hL : a * quad3 a b c d e f x y z =
      a * (a * (x * x)) + a * (b * (y * y)) + a * (c * (z * z)) +
      2 * (a * (d * (x * y))) + 2 * (a * (e * (x * z))) + 2 * (a * (f * (y * z))) := by
    simp only [quad3, Int.mul_add, mul_two_assoc]
  have hsq : (a * x + d * y + e * z) * (a * x + d * y + e * z) =
      a * (a * (x * x)) + d * (d * (y * y)) + e * (e * (z * z)) +
      2 * (a * (d * (x * y))) + 2 * (a * (e * (x * z))) + 2 * (d * (e * (y * z))) := by
    rw [sq_add3 (a * x) (d * y) (e * z),
        mul_pair_sq a x, mul_pair_sq d y, mul_pair_sq e z,
        mul_pair_cross a x d y, mul_pair_cross a x e z, mul_pair_cross d y e z]
  have hq2 : quad2 (a * b - d * d) (a * f - d * e) (a * c - e * e) y z =
      (a * (b * (y * y)) - d * (d * (y * y))) +
      (2 * (a * (f * (y * z))) - 2 * (d * (e * (y * z)))) +
      (a * (c * (z * z)) - e * (e * (z * z))) := by
    unfold quad2
    rw [Int.sub_mul, Int.sub_mul, two_mul_sub_assoc,
        Int.mul_assoc a b (y * y), Int.mul_assoc d d (y * y),
        Int.mul_assoc a c (z * z), Int.mul_assoc e e (z * z),
        Int.mul_assoc a f (y * z), Int.mul_assoc d e (y * z)]
  rw [hL, hsq, hq2]
  omega

/-- Algebraic identity showing the Schur 2x2 determinant `m3` equals `a * det3`. -/
theorem m3_eq_a_mul_det3 (a b c d e f : Int) :
    (a * b - d * d) * (a * c - e * e) - (a * f - d * e) * (a * f - d * e) =
      a * det3 a b c d e f := by
  have h1 : (a * b - d * d) * (a * c - e * e) =
      a * (a * (b * c)) - a * (b * (e * e)) - (a * (d * (d * c)) - d * (d * (e * e))) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
        mul_pair_cross a b a c,
        Int.mul_assoc a b (e * e),
        Int.mul_comm (d * d) (a * c), mul_pair_cross a c d d,
        Int.mul_comm c d,
        Int.mul_assoc d d (e * e)]
  have h2 : (a * f - d * e) * (a * f - d * e) =
      a * (a * (f * f)) - a * (d * (f * e)) - (a * (d * (f * e)) - d * (d * (e * e))) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm (d * e) (a * f),
        mul_pair_sq a f, mul_pair_sq d e, mul_pair_cross a f d e]
  have hR : a * det3 a b c d e f =
      (a * (a * (b * c)) - a * (a * (f * f))) -
      (a * (d * (d * c)) - a * (d * (f * e))) +
      (a * (d * (f * e)) - a * (b * (e * e))) := by
    simp only [det3, Int.mul_add, Int.mul_sub]
    have h_edf : a * (e * (d * f)) = a * (d * (f * e)) := by
      rw [Int.mul_left_comm e d f, Int.mul_comm e f]
    have h_ebe : a * (e * (b * e)) = a * (b * (e * e)) := by
      rw [Int.mul_left_comm e b e]
    rw [h_edf, h_ebe]
  rw [h1, h2, hR]
  omega

/-- 3x3 Sylvester positive-definiteness criterion (integer-scaled):
    if `a > 0`, `m2 = a*b - d^2 > 0`, and `m3 = (a*b - d^2)*(a*c - e^2) - (a*f - d*e)^2 > 0`,
    then `Q(x,y,z) > 0` for all `(x,y,z) ≠ (0,0,0)`. -/
theorem sylvester_3x3_pos_def (a b c d e f x y z : Int)
    (ha : a > 0)
    (hm2 : a * b - d * d > 0)
    (hm3 : (a * b - d * d) * (a * c - e * e) - (a * f - d * e) * (a * f - d * e) > 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    quad3 a b c d e f x y z > 0 := by
  have hid := schur_3x3_quadratic_identity a b c d e f x y z
  have hsq_nonneg : (a * x + d * y + e * z) * (a * x + d * y + e * z) ≥ 0 :=
    int_sq_nonneg _
  have hpos : a * quad3 a b c d e f x y z > 0 := by
    by_cases hyz : y = 0 ∧ z = 0
    · have hy : y = 0 := hyz.1
      have hz : z = 0 := hyz.2
      have hx : x ≠ 0 := by
        cases hne with
        | inl h => exact h
        | inr h =>
          cases h with
          | inl h' => omega
          | inr h' => omega
      subst hy
      subst hz
      have hax : a * x ≠ 0 := by
        intro h0
        exact hx (int_eq_zero_of_mul_pos_eq_zero ha h0)
      have hsq_pos : (a * x) * (a * x) > 0 := int_sq_pos (a * x) hax
      simp only [quad2, Int.mul_zero, Int.add_zero] at hid
      omega
    · have hyz_ne : y ≠ 0 ∨ z ≠ 0 := by
        by_cases hy : y = 0
        · right
          intro hz
          exact hyz ⟨hy, hz⟩
        · left
          exact hy
      have hq2_pos : quad2 (a * b - d * d) (a * f - d * e) (a * c - e * e) y z > 0 :=
        sylvester_2x2_pos_def (a * b - d * d) (a * f - d * e) (a * c - e * e) y z hm2 hm3 hyz_ne
      omega
  exact int_pos_of_mul_pos_pos ha hpos

/-! ## Axiom Audits -/

#print axioms int_sq_nonneg
#print axioms int_sq_pos
#print axioms sylvester_2x2_quadratic_identity
#print axioms sylvester_2x2_pos_def
#print axioms schur_3x3_quadratic_identity
#print axioms m3_eq_a_mul_det3
#print axioms sylvester_3x3_pos_def

end RiemannSylvester3x3
