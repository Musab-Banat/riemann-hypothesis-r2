/-
  runs/riemann/lean/RiemannWeilC2003Cert3x3.lean
  Status: UNCOMPILED_PENDING_CI (no local Lean 4 toolchain in this sandbox; ready for GitHub Actions CI #6 on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Concrete integer-scaled (S = 10^14) 3x3 positivity certificate for the compact time-domain
  C^1 even Legendre Weil Gram submatrix W_{2003, C^1-Leg}^{(3)} (333 prime powers < 2003,
  L = 0.5*log(2003) ≈ 3.801200668), backed by outward-rounded mpmath.iv exact-polynomial
  cross-convolution + universal Archimedean monomial-moment enclosures (R30, width < 1e-84):
    - a = S * W_{0,0} in [7851650,  7851651]
    - b = S * W_{1,1} in [12162806, 12162807]
    - c = S * W_{2,2} in [25708700, 25708701]
    - d = S * W_{0,1} in [9647958,  9647959]
    - e = S * W_{0,2} in [13327617, 13327618]
    - f = S * W_{1,2} in [17350945, 17350946]
    - Certified 2x2 Schur bounds:
        M2_lo = 7851650 * 12162806 - 9647959^2  = 2414982864219  > 0
        N2_lo = 7851650 * 25708700 - 13327618^2 = 24230312801076 > 0
        |a*f - d*e| <= 7649283455760
        M3_lo = M2_lo * N2_lo - 7649283455760^2 = 4252822701171387922044 > 0.
-/

namespace RiemannWeilC2003Cert3x3

/-- 2x2 symmetric quadratic form `A*y^2 + 2*B*y*z + C*z^2`. -/
def quad2 (A B C y z : Int) : Int :=
  A * (y * y) + 2 * B * (y * z) + C * (z * z)

/-- 3x3 symmetric quadratic form `a*x^2 + b*y^2 + c*z^2 + 2*d*x*y + 2*e*x*z + 2*f*y*z`. -/
def quad3 (a b c d e f x y z : Int) : Int :=
  a * (x * x) + b * (y * y) + c * (z * z) +
  2 * d * (x * y) + 2 * e * (x * z) + 2 * f * (y * z)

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

/-- Certified 2x2 principal minor lower bound for `10^14 * W_{2003, C^1-Leg}^{(3)}`. -/
theorem weil_c2003_3x3_m2_lower_bound :
    (7851650 : Int) * 12162806 - 9647959 * 9647959 = 2414982864219 := by
  omega

/-- Certified 3x3 Schur determinant lower bound for `10^14 * W_{2003, C^1-Leg}^{(3)}`. -/
theorem weil_c2003_3x3_m3_lower_bound :
    (2414982864219 : Int) * 24230312801076 - 7649283455760 * 7649283455760 =
      4252822701171387922044 := by
  omega

/-- Concrete certified strict positive-definiteness of any symmetric 3x3 matrix
    lying inside the R30 `mpmath.iv`-certified enclosure of `10^14 * W_{2003, C^1-Leg}^{(3)}`. -/
theorem weil_c2003_3x3_pos_def_certified (a b c d e f x y z : Int)
    (ha_lo : (7851650 : Int) ≤ a) (ha_hi : a ≤ 7851651)
    (hb_lo : (12162806 : Int) ≤ b)
    (hc_lo : (25708700 : Int) ≤ c)
    (hd_lo : (9647958 : Int) ≤ d) (hd_hi : d ≤ 9647959)
    (he_lo : (13327617 : Int) ≤ e) (he_hi : e ≤ 13327618)
    (hf_lo : (17350945 : Int) ≤ f) (hf_hi : f ≤ 17350946)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    quad3 a b c d e f x y z > 0 := by
  have ha_pos : a > 0 := by omega
  have hab : (7851650 : Int) * 12162806 ≤ a * b :=
    int_mul_le_mul_of_nonneg 7851650 a 12162806 b (by omega) (by omega) ha_lo hb_lo
  have hd2 : d * d ≤ (9647959 : Int) * 9647959 :=
    int_sq_le_sq_of_abs_le d 9647959 (by omega) hd_hi
  have hm2_eq : (7851650 : Int) * 12162806 - 9647959 * 9647959 = 2414982864219 :=
    weil_c2003_3x3_m2_lower_bound
  have hm2_ge : (2414982864219 : Int) ≤ a * b - d * d := by omega
  have hm2_pos : a * b - d * d > 0 := by omega
  have hac : (7851650 : Int) * 25708700 ≤ a * c :=
    int_mul_le_mul_of_nonneg 7851650 a 25708700 c (by omega) (by omega) ha_lo hc_lo
  have he2 : e * e ≤ (13327618 : Int) * 13327618 :=
    int_sq_le_sq_of_abs_le e 13327618 (by omega) he_hi
  have hn2_ge : (24230312801076 : Int) ≤ a * c - e * e := by omega
  have haf_lo : (7851650 : Int) * 17350945 ≤ a * f :=
    int_mul_le_mul_of_nonneg 7851650 a 17350945 f (by omega) (by omega) ha_lo hf_lo
  have haf_hi : a * f ≤ (7851651 : Int) * 17350946 :=
    int_mul_le_mul_of_nonneg a 7851651 f 17350946 (by omega) (by omega) ha_hi hf_hi
  have hde_lo : (9647958 : Int) * 13327617 ≤ d * e :=
    int_mul_le_mul_of_nonneg 9647958 d 13327617 e (by omega) (by omega) hd_lo he_lo
  have hde_hi : d * e ≤ (9647959 : Int) * 13327618 :=
    int_mul_le_mul_of_nonneg d 9647959 e 13327618 (by omega) (by omega) hd_hi he_hi
  have hschur_lo : (-7649283455760 : Int) ≤ a * f - d * e := by omega
  have hschur_hi : a * f - d * e ≤ 7649283455760 := by omega
  have hschur_sq : (a * f - d * e) * (a * f - d * e) ≤ (7649283455760 : Int) * 7649283455760 :=
    int_sq_le_sq_of_abs_le (a * f - d * e) 7649283455760 hschur_lo hschur_hi
  have hprod : (2414982864219 : Int) * 24230312801076 ≤ (a * b - d * d) * (a * c - e * e) :=
    int_mul_le_mul_of_nonneg 2414982864219 (a * b - d * d) 24230312801076 (a * c - e * e)
      (by omega) (by omega) hm2_ge hn2_ge
  have hm3_eq := weil_c2003_3x3_m3_lower_bound
  have hm3_pos : (a * b - d * d) * (a * c - e * e) - (a * f - d * e) * (a * f - d * e) > 0 := by
    omega
  exact sylvester_3x3_pos_def a b c d e f x y z ha_pos hm2_pos hm3_pos hne

#print axioms weil_c2003_3x3_m2_lower_bound
#print axioms weil_c2003_3x3_m3_lower_bound
#print axioms weil_c2003_3x3_pos_def_certified

end RiemannWeilC2003Cert3x3
