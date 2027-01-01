/-
  runs/riemann/lean/RiemannSylvester4x4.lean
  Status: UNCOMPILED_PENDING_CI (no local Lean 4 toolchain in this sandbox; ready for GitHub Actions CI #7 on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Self-contained pure Lean 4.36.0 core proof of:
  1. `sq_add4`: four-term integer square expansion identity.
  2. `schur_4x4_quadratic_identity`: exact 4x4-to-3x3 Schur-complement / completing-the-square identity
     for symmetric 4x4 Gram forms over `Int`.
  3. `sylvester_4x4_pos_def`: general integer-scaled 4x4 Sylvester positive-definiteness criterion
     for Weil Gram submatrices via reduction to the 3x3 Schur complement.
-/

namespace RiemannSylvester4x4

/-- 2x2 symmetric quadratic form `A*y^2 + 2*B*y*z + C*z^2`. -/
def quad2 (A B C y z : Int) : Int :=
  A * (y * y) + 2 * B * (y * z) + C * (z * z)

/-- 3x3 symmetric quadratic form `a*x^2 + b*y^2 + c*z^2 + 2*d*x*y + 2*e*x*z + 2*f*y*z`. -/
def quad3 (a b c d e f x y z : Int) : Int :=
  a * (x * x) + b * (y * y) + c * (z * z) +
  2 * d * (x * y) + 2 * e * (x * z) + 2 * f * (y * z)

/-- 4x4 symmetric quadratic form for `[[a, u, v, w], [u, b, d, e], [v, d, c, f], [w, e, f, g]]`. -/
def quad4 (a b c g u v w d e f x y z t : Int) : Int :=
  a * (x * x) + b * (y * y) + c * (z * z) + g * (t * t) +
  2 * u * (x * y) + 2 * v * (x * z) + 2 * w * (x * t) +
  2 * d * (y * z) + 2 * e * (y * t) + 2 * f * (z * t)

private theorem int_sq_nonneg (t : Int) : t * t ≥ 0 := by
  by_cases h : t ≥ 0
  · exact Int.mul_nonneg h h
  · have hn : -t ≥ 0 := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hn hn

private theorem int_sq_pos (t : Int) (ht : t ≠ 0) : t * t > 0 := by
  by_cases h : t > 0
  · exact Int.mul_pos h h
  · have hn : -t > 0 := by omega
    rw [← Int.neg_mul_neg]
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

/-- Four-term integer square expansion identity. -/
theorem sq_add4 (p q r s : Int) :
    (p + q + r + s) * (p + q + r + s) =
      p * p + q * q + r * r + s * s +
      2 * (p * q) + 2 * (p * r) + 2 * (p * s) +
      2 * (q * r) + 2 * (q * s) + 2 * (r * s) := by
  have h1 : (p + q + r + s) * (p + q + r + s) =
      (p + q + r) * (p + q + r) + (p + q + r) * s + (s * (p + q + r) + s * s) := by
    rw [Int.add_mul (p + q + r) s, Int.mul_add (p + q + r) (p + q + r) s,
        Int.mul_add s (p + q + r) s]
  have h2 : (p + q + r) * s = p * s + q * s + r * s := by
    rw [Int.add_mul (p + q) r s, Int.add_mul p q s]
  have h3 : s * (p + q + r) = p * s + q * s + r * s := by
    rw [Int.mul_add s (p + q) r, Int.mul_add s p q,
        Int.mul_comm s p, Int.mul_comm s q, Int.mul_comm s r]
  rw [h1, sq_add3 p q r, h2, h3]
  omega

private theorem sylvester_2x2_quadratic_identity (A B C y z : Int) :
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

private theorem sylvester_2x2_pos_def (A B C y z : Int)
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

private theorem schur_3x3_quadratic_identity (a b c d e f x y z : Int) :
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

private theorem sylvester_3x3_pos_def (a b c d e f x y z : Int)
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

/-- Exact 4x4-to-3x3 Schur-complement / completing-the-square identity over `Int`. -/
theorem schur_4x4_quadratic_identity (a b c g u v w d e f x y z t : Int) :
    a * quad4 a b c g u v w d e f x y z t =
      (a * x + u * y + v * z + w * t) * (a * x + u * y + v * z + w * t) +
      quad3 (a * b - u * u) (a * c - v * v) (a * g - w * w)
            (a * d - u * v) (a * e - u * w) (a * f - v * w) y z t := by
  have hL : a * quad4 a b c g u v w d e f x y z t =
      a * (a * (x * x)) + a * (b * (y * y)) + a * (c * (z * z)) + a * (g * (t * t)) +
      2 * (a * (u * (x * y))) + 2 * (a * (v * (x * z))) + 2 * (a * (w * (x * t))) +
      2 * (a * (d * (y * z))) + 2 * (a * (e * (y * t))) + 2 * (a * (f * (z * t))) := by
    simp only [quad4, Int.mul_add, mul_two_assoc]
  have hsq : (a * x + u * y + v * z + w * t) * (a * x + u * y + v * z + w * t) =
      a * (a * (x * x)) + u * (u * (y * y)) + v * (v * (z * z)) + w * (w * (t * t)) +
      2 * (a * (u * (x * y))) + 2 * (a * (v * (x * z))) + 2 * (a * (w * (x * t))) +
      2 * (u * (v * (y * z))) + 2 * (u * (w * (y * t))) + 2 * (v * (w * (z * t))) := by
    rw [sq_add4 (a * x) (u * y) (v * z) (w * t),
        mul_pair_sq a x, mul_pair_sq u y, mul_pair_sq v z, mul_pair_sq w t,
        mul_pair_cross a x u y, mul_pair_cross a x v z, mul_pair_cross a x w t,
        mul_pair_cross u y v z, mul_pair_cross u y w t, mul_pair_cross v z w t]
  have hq3 : quad3 (a * b - u * u) (a * c - v * v) (a * g - w * w)
                   (a * d - u * v) (a * e - u * w) (a * f - v * w) y z t =
      (a * (b * (y * y)) - u * (u * (y * y))) +
      (a * (c * (z * z)) - v * (v * (z * z))) +
      (a * (g * (t * t)) - w * (w * (t * t))) +
      (2 * (a * (d * (y * z))) - 2 * (u * (v * (y * z)))) +
      (2 * (a * (e * (y * t))) - 2 * (u * (w * (y * t)))) +
      (2 * (a * (f * (z * t))) - 2 * (v * (w * (z * t)))) := by
    unfold quad3
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul,
        two_mul_sub_assoc, two_mul_sub_assoc, two_mul_sub_assoc,
        Int.mul_assoc a b (y * y), Int.mul_assoc u u (y * y),
        Int.mul_assoc a c (z * z), Int.mul_assoc v v (z * z),
        Int.mul_assoc a g (t * t), Int.mul_assoc w w (t * t),
        Int.mul_assoc a d (y * z), Int.mul_assoc u v (y * z),
        Int.mul_assoc a e (y * t), Int.mul_assoc u w (y * t),
        Int.mul_assoc a f (z * t), Int.mul_assoc v w (z * t)]
  rw [hL, hsq, hq3]
  omega

/-- General integer-scaled 4x4 Sylvester positive-definiteness criterion via 3x3 Schur complement. -/
theorem sylvester_4x4_pos_def (a b c g u v w d e f x y z t : Int)
    (ha : a > 0)
    (hs1 : a * b - u * u > 0)
    (hs2 : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) > 0)
    (hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have hid := schur_4x4_quadratic_identity a b c g u v w d e f x y z t
  have hsq_nonneg : (a * x + u * y + v * z + w * t) * (a * x + u * y + v * z + w * t) ≥ 0 :=
    int_sq_nonneg _
  have hpos : a * quad4 a b c g u v w d e f x y z t > 0 := by
    by_cases hyzt : y = 0 ∧ z = 0 ∧ t = 0
    · have hy : y = 0 := hyzt.1
      have hz : z = 0 := hyzt.2.1
      have ht : t = 0 := hyzt.2.2
      have hx : x ≠ 0 := by
        cases hne with
        | inl h => exact h
        | inr h =>
          cases h with
          | inl h' => omega
          | inr h' =>
            cases h' with
            | inl h'' => omega
            | inr h'' => omega
      subst hy
      subst hz
      subst ht
      have hax : a * x ≠ 0 := by
        intro h0
        exact hx (int_eq_zero_of_mul_pos_eq_zero ha h0)
      have hsq_pos : (a * x) * (a * x) > 0 := int_sq_pos (a * x) hax
      simp only [quad3, Int.mul_zero, Int.add_zero] at hid
      omega
    · have hyzt_ne : y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0 := by
        by_cases hy : y = 0
        · right
          by_cases hz : z = 0
          · right
            intro ht
            exact hyzt ⟨hy, hz, ht⟩
          · left
            exact hz
        · left
          exact hy
      have hq3_pos :
          quad3 (a * b - u * u) (a * c - v * v) (a * g - w * w)
                (a * d - u * v) (a * e - u * w) (a * f - v * w) y z t > 0 :=
        sylvester_3x3_pos_def
          (a * b - u * u) (a * c - v * v) (a * g - w * w)
          (a * d - u * v) (a * e - u * w) (a * f - v * w)
          y z t hs1 hs2 hs3 hyzt_ne
      omega
  exact int_pos_of_mul_pos_pos ha hpos

#print axioms sq_add4
#print axioms schur_4x4_quadratic_identity
#print axioms sylvester_4x4_pos_def

end RiemannSylvester4x4
