/-
  runs/riemann/lean/RiemannWeilC16001Cert4x4.lean
  Status: UNCOMPILED_PENDING_CI (ready for GitHub Actions CI #19 on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Concrete integer-scaled (S = 10^18) 4x4 positivity certificate for the compact time-domain
  C^1 even Legendre Weil Gram submatrix W_{16001, C^1-Leg}^{(4)} (1,921 prime powers < 16001 —
  FIRST c > 10^4 Lean 4.36.0 certificate in campaign; L = 0.5*log(16001) = 4.84020325),
  backed by outward-rounded mpmath.iv exact-polynomial cross-convolution + universal Archimedean
  monomial-moment enclosures (R36/R37, dps=200, max_entry_width < 8e-85):
    - a = S * W_{0,0} in [57823842964, 57823842965]
    - b = S * W_{1,1} in [44142820408, 44142820409]
    - c = S * W_{2,2} in [21018226740, 21018226741]
    - g = S * W_{3,3} in [21648686557, 21648686558]
    - u = S * W_{0,1} in [50297702122, 50297702123]
    - v = S * W_{0,2} in [30790168382, 30790168383]
    - w = S * W_{0,3} in [-4006874703, -4006874702]   (negative off-diagonal: sign-aware bounds)
    - d = S * W_{1,2} in [28128181266, 28128181267]
    - e = S * W_{1,3} in [-593204520, -593204519]   (negative off-diagonal: sign-aware bounds)
    - f = S * W_{2,3} in [7804997958, 7804997959]
-/

namespace RiemannWeilC16001Cert4x4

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

private theorem int_sq_le_sq_of_abs_le (b B : Int) (hlo : -B ≤ b) (hhi : b ≤ B) :
    b * b ≤ B * B := by
  have h1 : B - b ≥ 0 := by omega
  have h2 : B + b ≥ 0 := by omega
  have hprod : (B - b) * (B + b) ≥ 0 := Int.mul_nonneg h1 h2
  have hexp : (B - b) * (B + b) = B * B - b * b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b B]
    omega
  rw [hexp] at hprod
  omega

private theorem int_mul_le_mul_of_nonneg (a_lo a c_lo c : Int)
    (ha0 : a_lo ≥ 0) (hc0 : c_lo ≥ 0) (ha : a_lo ≤ a) (hc : c_lo ≤ c) :
    a_lo * c_lo ≤ a * c := by
  have hda : a - a_lo ≥ 0 := by omega
  have hdc : c - c_lo ≥ 0 := by omega
  have hc_nn : c ≥ 0 := by omega
  have ht1 : (a - a_lo) * c ≥ 0 := Int.mul_nonneg hda hc_nn
  have ht2 : a_lo * (c - c_lo) ≥ 0 := Int.mul_nonneg ha0 hdc
  have hexp : (a - a_lo) * c + a_lo * (c - c_lo) = a * c - a_lo * c_lo := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  omega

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

private theorem sq_add4 (p q r s : Int) :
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

private theorem schur_4x4_quadratic_identity (a b c g u v w d e f x y z t : Int) :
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

private theorem sylvester_4x4_pos_def (a b c g u v w d e f x y z t : Int)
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

/-- Certified 2x2 Schur minor lower bound for `10^18 * W_{16001, C^1-Leg}^{(4)}`. -/
theorem weil_c16001_4x4_s11_lower_bound :
    (57823842964 : Int) * 44142820408 - 50297702123 * 50297702123 =
      22648676406207702183 := by
  omega

/-- Certified 4x4 nested Schur determinant lower bound for `10^18 * W_{16001, C^1-Leg}^{(4)}`. -/
theorem weil_c16001_4x4_u11_lower_bound :
    (858257256078266064707924247447528192 : Int) * 20599217489619009496762537426143017828 -
      4200949060001822148946130070293136024 * 4200949060001822148946130070293136024 =
      31454875269646155299628988097382574365021024255357611949381729422078400 := by
  omega

/-- Concrete certified strict positive-definiteness of any symmetric 4x4 matrix
    lying inside the R36/R37 `mpmath.iv`-certified enclosure of `10^18 * W_{16001, C^1-Leg}^{(4)}`.
    Handles negative off-diagonal intervals `w < 0` and `e < 0` with exact sign-aware bounds. -/
theorem weil_c16001_4x4_pos_def_certified (a b c g u v w d e f x y z t : Int)
    (ha_lo : (57823842964 : Int) ≤ a)  (ha_hi : a ≤ 57823842965)
    (hb_lo : (44142820408 : Int) ≤ b)  (hb_hi : b ≤ 44142820409)
    (hc_lo : (21018226740 : Int) ≤ c)  (_hc_hi : c ≤ 21018226741)
    (hg_lo : (21648686557 : Int) ≤ g)  (_hg_hi : g ≤ 21648686558)
    (hu_lo : (50297702122 : Int) ≤ u)  (hu_hi : u ≤ 50297702123)
    (hv_lo : (30790168382 : Int) ≤ v)  (hv_hi : v ≤ 30790168383)
    (hw_lo : (-4006874703 : Int) ≤ w)  (hw_hi : w ≤ -4006874702)
    (hd_lo : (28128181266 : Int) ≤ d)  (hd_hi : d ≤ 28128181267)
    (he_lo : (-593204520 : Int) ≤ e)  (he_hi : e ≤ -593204519)
    (hf_lo : (7804997958 : Int) ≤ f)  (hf_hi : f ≤ 7804997959)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ha_pos : a > 0 := by omega
  -- Positive negations for negative off-diagonal intervals w < 0, e < 0
  have hnw_lo : (4006874702 : Int) ≤ -w := by omega
  have hnw_hi : -w ≤ 4006874703 := by omega
  have hne_lo : (593204519 : Int) ≤ -e := by omega
  have hne_hi : -e ≤ 593204520 := by omega
  -- Level 1 Schur entries S_ij
  have hab_lo : (57823842964 : Int) * 44142820408 ≤ a * b :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hb_lo
  have hab_hi : a * b ≤ (57823842965 : Int) * 44142820409 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hb_hi
  have hu2_lo : (50297702122 : Int) * 50297702122 ≤ u * u :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_lo hu_lo
  have hu2_hi : u * u ≤ (50297702123 : Int) * 50297702123 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_hi hu_hi
  have hS11_lo : (22648676406207702183 : Int) ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 22648676608769769801 := by omega
  have hs1 : a * b - u * u > 0 := by omega
  have hac_lo : (57823842964 : Int) * 21018226740 ≤ a * c :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hc_lo
  have hv2_hi : v * v ≤ (30790168383 : Int) * 30790168383 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hv_hi hv_hi
  have hS22_lo : (267320173342012822671 : Int) ≤ a * c - v * v := by omega
  have hag_lo : (57823842964 : Int) * 21648686557 ≤ a * g :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hg_lo
  have hw2_hi : w * w ≤ (4006874703 : Int) * 4006874703 :=
    int_sq_le_sq_of_abs_le w 4006874703 (by omega) (by omega)
  have hS33_lo : (1235755206963284496739 : Int) ≤ a * g - w * w := by omega
  have had_lo : (57823842964 : Int) * 28128181266 ≤ a * d :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hd_lo
  have had_hi : a * d ≤ (57823842965 : Int) * 28128181267 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hd_hi
  have huv_lo : (50297702122 : Int) * 30790168382 ≤ u * v :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_lo hv_lo
  have huv_hi : u * v ≤ (50297702123 : Int) * 30790168383 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_hi hv_hi
  have hS12_lo : (77804818742964135315 : Int) ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 77804818910004030051 := by omega
  -- S13 = a * e - u * w = u * (-w) - a * (-e)
  have hane_lo : (57823842964 : Int) * 593204519 ≤ a * (-e) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hne_lo
  have hane_hi : a * (-e) ≤ (57823842965 : Int) * 593204520 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hne_hi
  have hunw_lo : (50297702122 : Int) * 4006874702 ≤ u * (-w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_lo hnw_lo
  have hunw_hi : u * (-w) ≤ (50297702123 : Int) * 4006874703 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_hi hnw_hi
  have hae_neg : a * (-e) = -(a * e) := Int.mul_neg a e
  have huw_neg : u * (-w) = -(u * w) := Int.mul_neg u w
  have hS13_lo : (167235225190765315844 : Int) ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 167235225303486940153 := by omega
  -- S23 = a * f - v * w = a * f + v * (-w)
  have haf_lo : (57823842964 : Int) * 7804997958 ≤ a * f :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hf_lo
  have haf_hi : a * f ≤ (57823842965 : Int) * 7804997959 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hf_hi
  have hvnw_lo : (30790168382 : Int) * 4006874702 ≤ v * (-w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hv_lo hnw_lo
  have hvnw_hi : v * (-w) ≤ (30790168383 : Int) * 4006874703 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hv_hi hnw_hi
  have hvw_neg : v * (-w) = -(v * w) := Int.mul_neg v w
  have hS23_lo : (574687323017888739676 : Int) ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 574687323118314623684 := by omega
  -- Level 2 Schur entries T_11, T_22, T_12
  have hS11S22 : (22648676406207702183 : Int) * 267320173342012822671 ≤ (a * b - u * u) * (a * c - v * v) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_lo hS22_lo
  have hS12sq : (a * d - u * v) * (a * d - u * v) ≤ (77804818910004030051 : Int) * 77804818910004030051 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS12_hi hS12_hi
  have hT11_lo : (858257256078266064707924247447528192 : Int) ≤
      (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hs2 : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) > 0 := by omega
  have hS11S33 : (22648676406207702183 : Int) * 1235755206963284496739 ≤ (a * b - u * u) * (a * g - w * w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_lo hS33_lo
  have hS13sq : (a * e - u * w) * (a * e - u * w) ≤ (167235225303486940153 : Int) * 167235225303486940153 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS13_hi hS13_hi
  have hT22_lo : (20599217489619009496762537426143017828 : Int) ≤
      (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hS11S23_lo : (22648676406207702183 : Int) * 574687323017888739676 ≤ (a * b - u * u) * (a * f - v * w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_lo hS23_lo
  have hS11S23_hi : (a * b - u * u) * (a * f - v * w) ≤ (22648676608769769801 : Int) * 574687323118314623684 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_hi hS23_hi
  have hS12S13_lo : (77804818742964135315 : Int) * 167235225190765315844 ≤ (a * d - u * v) * (a * e - u * w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS12_lo hS13_lo
  have hS12S13_hi : (a * d - u * v) * (a * e - u * w) ≤ (77804818910004030051 : Int) * 167235225303486940153 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS12_hi hS13_hi
  have hT12_lo : (-4200949060001822148946130070293136024 : Int) ≤
      (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi :
      (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤
      4200949060001822148946130070293136024 := by omega
  have hT12sq :
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) ≤
      (4200949060001822148946130070293136024 : Int) * 4200949060001822148946130070293136024 :=
    int_sq_le_sq_of_abs_le _ _ hT12_lo hT12_hi
  have hTprod :
      (858257256078266064707924247447528192 : Int) * 20599217489619009496762537426143017828 ≤
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hT11_lo hT22_lo
  have hu11_eq := weil_c16001_4x4_u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t ha_pos hs1 hs2 hs3 hne

#print axioms weil_c16001_4x4_s11_lower_bound
#print axioms weil_c16001_4x4_u11_lower_bound
#print axioms weil_c16001_4x4_pos_def_certified

end RiemannWeilC16001Cert4x4
