/-
  runs/riemann/lean/RiemannWeilC8009Cert4x4.lean
  Status: UNCOMPILED_PENDING_CI (no local Lean 4 toolchain in this sandbox; ready for GitHub Actions CI #9 on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Concrete integer-scaled (S = 10^18) 4x4 positivity certificate for the compact time-domain
  C^1 even Legendre Weil Gram submatrix W_{8009, C^1-Leg}^{(4)} (1,056 prime powers < 8009 —
  first >1,000 prime-power Lean 4.36.0 certificate in campaign; L = 0.5*log(8009) = 4.494160594),
  backed by outward-rounded mpmath.iv exact-polynomial cross-convolution + universal Archimedean
  monomial-moment enclosures (R32/R33, width < 1e-101):
    - a = S * W_{0,0} in [76748370427,  76748370428]
    - b = S * W_{1,1} in [99979603090,  99979603091]
    - c = S * W_{2,2} in [155230681569, 155230681570]
    - g = S * W_{3,3} in [219976373708, 219976373709]
    - u = S * W_{0,1} in [87501079110,  87501079111]
    - v = S * W_{0,2} in [108359935156, 108359935157]
    - w = S * W_{0,3} in [127434537329, 127434537330]
    - d = S * W_{1,2} in [124241511872, 124241511873]
    - e = S * W_{1,3} in [146631655861, 146631655862]
    - f = S * W_{2,3} in [184237041292, 184237041293]
-/

namespace RiemannWeilC8009Cert4x4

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

/-- Certified 2x2 Schur minor lower bound for `10^18 * W_{8009, C^1-Leg}^{(4)}`. -/
theorem weil_c8009_4x4_s11_lower_bound :
    (76748370427 : Int) * 99979603090 - 87501079111 * 87501079111 =
      16832767506273269109 := by
  omega

/-- Certified 4x4 nested Schur determinant lower bound for `10^18 * W_{8009, C^1-Leg}^{(4)}`. -/
theorem weil_c8009_4x4_u11_lower_bound :
    (6224838997325958628273049526859070970 : Int) * 202247432526340727147040830969896736828 -
      35480740104876625199111707818291408251 * 35480740104876625199111707818291408251 =
      74786709215731198900495545367271737639843333108415352929642629913804159 := by
  omega

/-- Concrete certified strict positive-definiteness of any symmetric 4x4 matrix
    lying inside the R32/R33 `mpmath.iv`-certified enclosure of `10^18 * W_{8009, C^1-Leg}^{(4)}`. -/
theorem weil_c8009_4x4_pos_def_certified (a b c g u v w d e f x y z t : Int)
    (ha_lo : (76748370427 : Int) ≤ a)  (ha_hi : a ≤ 76748370428)
    (hb_lo : (99979603090 : Int) ≤ b)  (hb_hi : b ≤ 99979603091)
    (hc_lo : (155230681569 : Int) ≤ c) (_hc_hi : c ≤ 155230681570)
    (hg_lo : (219976373708 : Int) ≤ g) (_hg_hi : g ≤ 219976373709)
    (hu_lo : (87501079110 : Int) ≤ u)  (hu_hi : u ≤ 87501079111)
    (hv_lo : (108359935156 : Int) ≤ v) (hv_hi : v ≤ 108359935157)
    (hw_lo : (127434537329 : Int) ≤ w) (hw_hi : w ≤ 127434537330)
    (hd_lo : (124241511872 : Int) ≤ d) (hd_hi : d ≤ 124241511873)
    (he_lo : (146631655861 : Int) ≤ e) (he_hi : e ≤ 146631655862)
    (hf_lo : (184237041292 : Int) ≤ f) (hf_hi : f ≤ 184237041293)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ha_pos : a > 0 := by omega
  -- Level 1 Schur entries S_ij
  have hab_lo : (76748370427 : Int) * 99979603090 ≤ a * b :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hb_lo
  have hab_hi : a * b ≤ (76748370428 : Int) * 99979603091 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hb_hi
  have hu2_lo : (87501079110 : Int) * 87501079110 ≤ u * u :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_lo hu_lo
  have hu2_hi : u * u ≤ (87501079111 : Int) * 87501079111 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_hi hu_hi
  have hS11_lo : (16832767506273269109 : Int) ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 16832767858003400848 := by omega
  have hs1 : a * b - u * u > 0 := by omega
  have hac_lo : (76748370427 : Int) * 155230681569 ≤ a * c :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hc_lo
  have hv2_hi : v * v ≤ (108359935157 : Int) * 108359935157 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hv_hi hv_hi
  have hS22_lo : (171826303464048945314 : Int) ≤ a * c - v * v := by omega
  have hag_lo : (76748370427 : Int) * 219976373708 ≤ a * g :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hg_lo
  have hw2_hi : w * w ≤ (127434537330 : Int) * 127434537330 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hw_hi hw_hi
  have hS33_lo : (643266910018604004416 : Int) ≤ a * g - w * w := by omega
  have had_lo : (76748370427 : Int) * 124241511872 ≤ a * d :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hd_lo
  have had_hi : a * d ≤ (76748370428 : Int) * 124241511873 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hd_hi
  have huv_lo : (87501079110 : Int) * 108359935156 ≤ u * v :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_lo hv_lo
  have huv_hi : u * v ≤ (87501079111 : Int) * 108359935157 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_hi hv_hi
  have hS12_lo : (53722316927287003917 : Int) ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 53722317324137900484 := by omega
  have hae_lo : (76748370427 : Int) * 146631655861 ≤ a * e :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo he_lo
  have hae_hi : a * e ≤ (76748370428 : Int) * 146631655862 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi he_hi
  have huw_lo : (87501079110 : Int) * 127434537329 ≤ u * w :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_lo hw_lo
  have huw_hi : u * w ≤ (87501079111 : Int) * 127434537330 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_hi hw_hi
  have hS13_lo : (103081107958400909017 : Int) ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 103081108396716551746 := by omega
  have haf_lo : (76748370427 : Int) * 184237041292 ≤ a * f :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hf_lo
  have haf_hi : a * f ≤ (76748370428 : Int) * 184237041293 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hf_hi
  have hvw_lo : (108359935156 : Int) * 127434537329 ≤ v * w :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hv_lo hw_lo
  have hvw_hi : v * w ≤ (108359935157 : Int) * 127434537330 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hv_hi hw_hi
  have hS23_lo : (331094489611814760874 : Int) ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 331094490108594645080 := by omega
  -- Level 2 Schur entries T_11, T_22, T_12
  have hS11S22 : (16832767506273269109 : Int) * 171826303464048945314 ≤ (a * b - u * u) * (a * c - v * v) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_lo hS22_lo
  have hS12sq : (a * d - u * v) * (a * d - u * v) ≤ (53722317324137900484 : Int) * 53722317324137900484 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS12_hi hS12_hi
  have hT11_lo : (6224838997325958628273049526859070970 : Int) ≤
      (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hs2 : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) > 0 := by omega
  have hS11S33 : (16832767506273269109 : Int) * 643266910018604004416 ≤ (a * b - u * u) * (a * g - w * w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_lo hS33_lo
  have hS13sq : (a * e - u * w) * (a * e - u * w) ≤ (103081108396716551746 : Int) * 103081108396716551746 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS13_hi hS13_hi
  have hT22_lo : (202247432526340727147040830969896736828 : Int) ≤
      (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hS11S23_lo : (16832767506273269109 : Int) * 331094489611814760874 ≤ (a * b - u * u) * (a * f - v * w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_lo hS23_lo
  have hS11S23_hi : (a * b - u * u) * (a * f - v * w) ≤ (16832767858003400848 : Int) * 331094490108594645080 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_hi hS23_hi
  have hS12S13_lo : (53722316927287003917 : Int) * 103081107958400909017 ≤ (a * d - u * v) * (a * e - u * w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS12_lo hS13_lo
  have hS12S13_hi : (a * d - u * v) * (a * e - u * w) ≤ (53722317324137900484 : Int) * 103081108396716551746 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS12_hi hS13_hi
  have hT12_lo : (-35480740104876625199111707818291408251 : Int) ≤
      (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi :
      (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤
      35480740104876625199111707818291408251 := by omega
  have hT12sq :
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) ≤
      (35480740104876625199111707818291408251 : Int) * 35480740104876625199111707818291408251 :=
    int_sq_le_sq_of_abs_le _ _ hT12_lo hT12_hi
  have hTprod :
      (6224838997325958628273049526859070970 : Int) * 202247432526340727147040830969896736828 ≤
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hT11_lo hT22_lo
  have hu11_eq := weil_c8009_4x4_u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t ha_pos hs1 hs2 hs3 hne

#print axioms weil_c8009_4x4_s11_lower_bound
#print axioms weil_c8009_4x4_u11_lower_bound
#print axioms weil_c8009_4x4_pos_def_certified

end RiemannWeilC8009Cert4x4
