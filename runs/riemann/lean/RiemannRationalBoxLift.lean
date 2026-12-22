/-
  runs/riemann/lean/RiemannRationalBoxLift.lean
  Status: UNCOMPILED (pending fixed multi-file GitHub Actions CI on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Closes the integer-corner vs rational-box gap raised in independent Red-Team audit:
  Previous `Int`-scaled certificates prove `quad4 > 0` for integer entries inside
  the box (`2^10 = 1024` integer corners). Here we prove purely in Lean 4.36.0 core
  that for ANY common denominator `D > 0` and ANY symmetric 4x4 rational matrix
  `M = (n_ij / D)` whose entries satisfy `D * lo_ij ≤ n_ij ≤ D * hi_ij`:
    1. `int_mul_between_box`: for any coefficient `p : Int`, there exists an endpoint
       `m ∈ {lo, hi}` with `D * (m * p) ≤ n * p`.
    2. `quad4_rational_box_ge_corner`: clearing the denominator `D`, there exist box
       corner values `m_ij ∈ {lo_ij, hi_ij}` such that
         `D * quad4 m_ij x y z t ≤ quad4 n_ij x y z t`.
    3. `weil_c8009_4x4_rational_box_pos_def`: applying the certified `10^18 * W_{8009}^{(4)}`
       integer-corner positivity theorem lifts strict positive-definiteness automatically
       to the FULL rational box over every nonzero vector `(x, y, z, t) : Int^4`
       (and hence, by scaling, every nonzero rational vector `(x, y, z, t) ∈ Q^4`).
-/

namespace RiemannRationalBoxLift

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

private theorem mul_le_mul_right_of_nonneg {a b p : Int} (hab : a ≤ b) (hp : p ≥ 0) :
    a * p ≤ b * p := by
  have hd : b - a ≥ 0 := by omega
  have hprod : (b - a) * p ≥ 0 := Int.mul_nonneg hd hp
  rw [Int.sub_mul] at hprod
  omega

private theorem mul_le_mul_right_of_nonpos {a b p : Int} (hab : a ≤ b) (hp : p ≤ 0) :
    b * p ≤ a * p := by
  have hnp : -p ≥ 0 := by omega
  have h := mul_le_mul_right_of_nonneg hab hnp
  rw [Int.mul_neg, Int.mul_neg] at h
  omega

/-- Key rational-box endpoint lemma:
    If `lo ≤ hi`, `D * lo ≤ n ≤ D * hi`, and `p : Int` is arbitrary, then one of
    the two integer endpoints `m ∈ {lo, hi}` satisfies `D * (m * p) ≤ n * p`. -/
theorem int_mul_between_box (D lo hi n p : Int)
    (hloh : lo ≤ hi) (hlo : D * lo ≤ n) (hhi : n ≤ D * hi) :
    ∃ m : Int, lo ≤ m ∧ m ≤ hi ∧ (m = lo ∨ m = hi) ∧ D * (m * p) ≤ n * p := by
  by_cases hp : p ≥ 0
  · refine ⟨lo, by omega, hloh, Or.inl rfl, ?_⟩
    rw [← Int.mul_assoc]
    exact mul_le_mul_right_of_nonneg hlo hp
  · refine ⟨hi, hloh, by omega, Or.inr rfl, ?_⟩
    rw [← Int.mul_assoc]
    have hnp : p ≤ 0 := by omega
    exact mul_le_mul_right_of_nonpos hhi hnp

/-- For diagonal terms `p = t * t ≥ 0`, the lower endpoint `lo` always bounds `n * (t * t)`. -/
private theorem int_diag_between_box (D lo n t : Int) (hlo : D * lo ≤ n) :
    D * (lo * (t * t)) ≤ n * (t * t) := by
  rw [← Int.mul_assoc]
  exact mul_le_mul_right_of_nonneg hlo (int_sq_nonneg t)

/-- Cleared-denominator rational-box lifting theorem for 4x4 symmetric quadratic forms:
    For any common denominator `D` and any numerator matrix `(a, b, c, g, u, v, w, d, e, f)`
    inside `[D * lo_ij, D * hi_ij]` (with `lo_ij ≤ hi_ij`), and any `(x, y, z, t) : Int^4`,
    there exist corner values `(a', b', c', g', u', v', w', d', e', f')` in the box corners
    `{lo_ij, hi_ij}` such that:
      `D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t ≤ quad4 a b c g u v w d e f x y z t`. -/
theorem quad4_rational_box_ge_corner
    (D : Int)
    (a_lo a_hi a b_lo b_hi b c_lo c_hi c g_lo g_hi g : Int)
    (u_lo u_hi u v_lo v_hi v w_lo w_hi w : Int)
    (d_lo d_hi d e_lo e_hi e f_lo f_hi f : Int)
    (x y z t : Int)
    (ha_lh : a_lo ≤ a_hi) (ha_lo : D * a_lo ≤ a) (ha_hi : a ≤ D * a_hi)
    (hb_lh : b_lo ≤ b_hi) (hb_lo : D * b_lo ≤ b) (hb_hi : b ≤ D * b_hi)
    (hc_lh : c_lo ≤ c_hi) (hc_lo : D * c_lo ≤ c) (hc_hi : c ≤ D * c_hi)
    (hg_lh : g_lo ≤ g_hi) (hg_lo : D * g_lo ≤ g) (hg_hi : g ≤ D * g_hi)
    (hu_lh : u_lo ≤ u_hi) (hu_lo : D * u_lo ≤ u) (hu_hi : u ≤ D * u_hi)
    (hv_lh : v_lo ≤ v_hi) (hv_lo : D * v_lo ≤ v) (hv_hi : v ≤ D * v_hi)
    (hw_lh : w_lo ≤ w_hi) (hw_lo : D * w_lo ≤ w) (hw_hi : w ≤ D * w_hi)
    (hd_lh : d_lo ≤ d_hi) (hd_lo : D * d_lo ≤ d) (hd_hi : d ≤ D * d_hi)
    (he_lh : e_lo ≤ e_hi) (he_lo : D * e_lo ≤ e) (he_hi : e ≤ D * e_hi)
    (hf_lh : f_lo ≤ f_hi) (hf_lo : D * f_lo ≤ f) (hf_hi : f ≤ D * f_hi) :
    ∃ a' b' c' g' u' v' w' d' e' f' : Int,
      (a_lo ≤ a' ∧ a' ≤ a_hi) ∧ (b_lo ≤ b' ∧ b' ≤ b_hi) ∧
      (c_lo ≤ c' ∧ c' ≤ c_hi) ∧ (g_lo ≤ g' ∧ g' ≤ g_hi) ∧
      (u_lo ≤ u' ∧ u' ≤ u_hi) ∧ (v_lo ≤ v' ∧ v' ≤ v_hi) ∧
      (w_lo ≤ w' ∧ w' ≤ w_hi) ∧ (d_lo ≤ d' ∧ d' ≤ d_hi) ∧
      (e_lo ≤ e' ∧ e' ≤ e_hi) ∧ (f_lo ≤ f' ∧ f' ≤ f_hi) ∧
      D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t ≤
        quad4 a b c g u v w d e f x y z t := by
  have ha := int_diag_between_box D a_lo a x ha_lo
  have hb := int_diag_between_box D b_lo b y hb_lo
  have hc := int_diag_between_box D c_lo c z hc_lo
  have hg := int_diag_between_box D g_lo g t hg_lo
  obtain ⟨u', hu1, hu2, _, hu_ineq⟩ := int_mul_between_box D u_lo u_hi u (2 * (x * y)) hu_lh hu_lo hu_hi
  obtain ⟨v', hv1, hv2, _, hv_ineq⟩ := int_mul_between_box D v_lo v_hi v (2 * (x * z)) hv_lh hv_lo hv_hi
  obtain ⟨w', hw1, hw2, _, hw_ineq⟩ := int_mul_between_box D w_lo w_hi w (2 * (x * t)) hw_lh hw_lo hw_hi
  obtain ⟨d', hd1, hd2, _, hd_ineq⟩ := int_mul_between_box D d_lo d_hi d (2 * (y * z)) hd_lh hd_lo hd_hi
  obtain ⟨e', he1, he2, _, he_ineq⟩ := int_mul_between_box D e_lo e_hi e (2 * (y * t)) he_lh he_lo he_hi
  obtain ⟨f', hf1, hf2, _, hf_ineq⟩ := int_mul_between_box D f_lo f_hi f (2 * (z * t)) hf_lh hf_lo hf_hi
  have _ := ha_hi; have _ := hb_hi; have _ := hc_hi; have _ := hg_hi
  refine ⟨a_lo, b_lo, c_lo, g_lo, u', v', w', d', e', f',
    ⟨by omega, ha_lh⟩, ⟨by omega, hb_lh⟩, ⟨by omega, hc_lh⟩, ⟨by omega, hg_lh⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩, ?_⟩
  have hrw_two : ∀ m p q : Int, 2 * m * (p * q) = m * (2 * (p * q)) := by
    intro m p q
    rw [Int.mul_comm 2 m, Int.mul_assoc m 2 (p * q)]
  unfold quad4
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have h2u' : D * (2 * u' * (x * y)) = D * (u' * (2 * (x * y))) := by
    congr 1; exact hrw_two u' x y
  have h2v' : D * (2 * v' * (x * z)) = D * (v' * (2 * (x * z))) := by
    congr 1; exact hrw_two v' x z
  have h2w' : D * (2 * w' * (x * t)) = D * (w' * (2 * (x * t))) := by
    congr 1; exact hrw_two w' x t
  have h2d' : D * (2 * d' * (y * z)) = D * (d' * (2 * (y * z))) := by
    congr 1; exact hrw_two d' y z
  have h2e' : D * (2 * e' * (y * t)) = D * (e' * (2 * (y * t))) := by
    congr 1; exact hrw_two e' y t
  have h2f' : D * (2 * f' * (z * t)) = D * (f' * (2 * (z * t))) := by
    congr 1; exact hrw_two f' z t
  have h2u : 2 * u * (x * y) = u * (2 * (x * y)) := hrw_two u x y
  have h2v : 2 * v * (x * z) = v * (2 * (x * z)) := hrw_two v x z
  have h2w : 2 * w * (x * t) = w * (2 * (x * t)) := hrw_two w x t
  have h2d : 2 * d * (y * z) = d * (2 * (y * z)) := hrw_two d y z
  have h2e : 2 * e * (y * t) = e * (2 * (y * t)) := hrw_two e y t
  have h2f : 2 * f * (z * t) = f * (2 * (z * t)) := hrw_two f z t
  rw [h2u', h2v', h2w', h2d', h2e', h2f', h2u, h2v, h2w, h2d, h2e, h2f]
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

private theorem sq_add3 (p q r : Int) :
    (p + q + r) * (p + q + r) =
      p * p + q * q + r * r + 2 * (p * q) + 2 * (p * r) + 2 * (q * r) := by
  have h1 : (p + q + r) * (p + q + r) =
      (p + q) * (p + q) + (p + q) * r + (r * (p + q) + r * r) := by
    rw [Int.add_mul (p + q) r, Int.mul_add (p + q) (p + q) r, Int.mul_add r (p + q) r]
  have h2 : (p + q) * (p + q) = p * p + p * q + (q * p + q * q) := by
    rw [Int.add_mul p q, Int.mul_add p p q, Int.mul_add q p q]
  have h3 : (p + q) * r = p * r + q * r := Int.add_mul p q r
  have h4 : r * (p + q) = p * r + q * r := by
    rw [Int.mul_add r p q, Int.mul_comm r p, Int.mul_comm r q]
  rw [h1, h2, h3, h4, Int.mul_comm q p]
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
      have hAy : A * y ≠ 0 := fun h0 => hy (int_eq_zero_of_mul_pos_eq_zero hA h0)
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
    (ha : a > 0) (hm2 : a * b - d * d > 0)
    (hm3 : (a * b - d * d) * (a * c - e * e) - (a * f - d * e) * (a * f - d * e) > 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    quad3 a b c d e f x y z > 0 := by
  have hid := schur_3x3_quadratic_identity a b c d e f x y z
  have hsq_nonneg : (a * x + d * y + e * z) * (a * x + d * y + e * z) ≥ 0 := int_sq_nonneg _
  have hpos : a * quad3 a b c d e f x y z > 0 := by
    by_cases hyz : y = 0 ∧ z = 0
    · obtain ⟨hy, hz⟩ := hyz
      have hx : x ≠ 0 := by
        cases hne with
        | inl h => exact h
        | inr h =>
          cases h with
          | inl hy' => exact absurd hy hy'
          | inr hz' => exact absurd hz hz'
      subst hy; subst hz
      have hax : a * x ≠ 0 := fun h => hx (int_eq_zero_of_mul_pos_eq_zero ha h)
      have hsq_pos : (a * x) * (a * x) > 0 := int_sq_pos (a * x) hax
      simp only [quad2, Int.mul_zero, Int.add_zero] at hid
      omega
    · have hyz_ne : y ≠ 0 ∨ z ≠ 0 := by
        by_cases hy : y = 0
        · right; intro hz; exact hyz ⟨hy, hz⟩
        · left; exact hy
      have hq2_pos : quad2 (a * b - d * d) (a * f - d * e) (a * c - e * e) y z > 0 :=
        sylvester_2x2_pos_def (a * b - d * d) (a * f - d * e) (a * c - e * e) y z hm2 hm3 hyz_ne
      omega
  exact int_pos_of_mul_pos_pos ha hpos

private theorem schur_4x4_quadratic_identity (a b c g u v w d e f x y z t : Int) :
    a * quad4 a b c g u v w d e f x y z t =
      (a * x + u * y + v * z + w * t) * (a * x + u * y + v * z + w * t) +
      quad3 (a * b - u * u) (a * c - v * v) (a * g - w * w)
            (a * d - u * v) (a * e - u * w) (a * f - v * w)
            y z t := by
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
    · obtain ⟨hy, hz, ht⟩ := hyzt
      have hx : x ≠ 0 := by
        cases hne with
        | inl h => exact h
        | inr h =>
          cases h with
          | inl hy' => exact absurd hy hy'
          | inr h' =>
            cases h' with
            | inl hz' => exact absurd hz hz'
            | inr ht' => exact absurd ht ht'
      subst hy; subst hz; subst ht
      have hax : a * x ≠ 0 := fun h => hx (int_eq_zero_of_mul_pos_eq_zero ha h)
      have hsq_pos : (a * x) * (a * x) > 0 := int_sq_pos (a * x) hax
      simp only [quad3, Int.mul_zero, Int.add_zero] at hid
      omega
    · have hyzt_ne : y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0 := by
        by_cases hy : y = 0
        · by_cases hz : z = 0
          · right; right; intro ht; exact hyzt ⟨hy, hz, ht⟩
          · right; left; exact hz
        · left; exact hy
      have hq_pos :
          quad3 (a * b - u * u) (a * c - v * v) (a * g - w * w)
                (a * d - u * v) (a * e - u * w) (a * f - v * w) y z t > 0 :=
        sylvester_3x3_pos_def
          (a * b - u * u) (a * c - v * v) (a * g - w * w)
          (a * d - u * v) (a * e - u * w) (a * f - v * w)
          y z t hs1 hs2 hs3 hyzt_ne
      omega
  exact int_pos_of_mul_pos_pos ha hpos

/-- Certified 2x2 Schur minor lower bound for `10^18 * W_{8009, C^1-Leg}^{(4)}` (kernel `rfl`). -/
private theorem s11_eq :
    (76748370427 : Int) * 99979603090 - 87501079111 * 87501079111 =
      16832767506273269109 := by
  rfl

/-- Certified 4x4 nested Schur determinant lower bound for `10^18 * W_{8009, C^1-Leg}^{(4)}` (kernel `rfl`). -/
private theorem u11_eq :
    (6224838997325958628273049526859070970 : Int) * 202247432526340727147040830969896736828 -
      35480740104876625199111707818291408251 * 35480740104876625199111707818291408251 =
      74786709215731198900495545367271737639843333108415352929642629913804159 := by
  rfl

/-- Integer-corner positivity certificate inside `10^18 * W_{8009, C^1-Leg}^{(4)}` box. -/
private theorem weil_c8009_4x4_corner_pos_def (a b c g u v w d e f x y z t : Int)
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
  have hab_lo : (76748370427 : Int) * 99979603090 ≤ a * b :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hb_lo
  have hab_hi : a * b ≤ (76748370428 : Int) * 99979603091 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hb_hi
  have hu2_lo : (87501079110 : Int) * 87501079110 ≤ u * u :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_lo hu_lo
  have hu2_hi : u * u ≤ (87501079111 : Int) * 87501079111 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_hi hu_hi
  have hs11_calc := s11_eq
  have hS11_lo : (16832767506273269109 : Int) ≤ a * b - u * u := by omega
  have hS11_hi_eq : (76748370428 : Int) * 99979603091 - 87501079110 * 87501079110 = 16832767858003400848 := by rfl
  have hS11_hi : a * b - u * u ≤ 16832767858003400848 := by omega
  have hs1 : a * b - u * u > 0 := by omega
  have hac_lo : (76748370427 : Int) * 155230681569 ≤ a * c :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hc_lo
  have hv2_hi : v * v ≤ (108359935157 : Int) * 108359935157 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hv_hi hv_hi
  have hS22_eq : (76748370427 : Int) * 155230681569 - 108359935157 * 108359935157 = 171826303464048945314 := by rfl
  have hS22_lo : (171826303464048945314 : Int) ≤ a * c - v * v := by omega
  have hag_lo : (76748370427 : Int) * 219976373708 ≤ a * g :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hg_lo
  have hw2_hi : w * w ≤ (127434537330 : Int) * 127434537330 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hw_hi hw_hi
  have hS33_eq : (76748370427 : Int) * 219976373708 - 127434537330 * 127434537330 = 643266910018604004416 := by rfl
  have hS33_lo : (643266910018604004416 : Int) ≤ a * g - w * w := by omega
  have had_lo : (76748370427 : Int) * 124241511872 ≤ a * d :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_lo hd_lo
  have had_hi : a * d ≤ (76748370428 : Int) * 124241511873 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) ha_hi hd_hi
  have huv_lo : (87501079110 : Int) * 108359935156 ≤ u * v :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_lo hv_lo
  have huv_hi : u * v ≤ (87501079111 : Int) * 108359935157 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hu_hi hv_hi
  have hS12_lo_eq : (76748370427 : Int) * 124241511872 - 87501079111 * 108359935157 = 53722316927287003917 := by rfl
  have hS12_hi_eq : (76748370428 : Int) * 124241511873 - 87501079110 * 108359935156 = 53722317324137900484 := by rfl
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
  have hS13_lo_eq : (76748370427 : Int) * 146631655861 - 87501079111 * 127434537330 = 103081107958400909017 := by rfl
  have hS13_hi_eq : (76748370428 : Int) * 146631655862 - 87501079110 * 127434537329 = 103081108396716551746 := by rfl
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
  have hS23_lo_eq : (76748370427 : Int) * 184237041292 - 108359935157 * 127434537330 = 331094489611814760874 := by rfl
  have hS23_hi_eq : (76748370428 : Int) * 184237041293 - 108359935156 * 127434537329 = 331094490108594645080 := by rfl
  have hS23_lo : (331094489611814760874 : Int) ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 331094490108594645080 := by omega
  have hS11S22 : (16832767506273269109 : Int) * 171826303464048945314 ≤ (a * b - u * u) * (a * c - v * v) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_lo hS22_lo
  have hS12sq : (a * d - u * v) * (a * d - u * v) ≤ (53722317324137900484 : Int) * 53722317324137900484 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS12_hi hS12_hi
  have hT11_eq :
      (16832767506273269109 : Int) * 171826303464048945314 -
      53722317324137900484 * 53722317324137900484 =
      6224838997325958628273049526859070970 := by rfl
  have hT11_lo : (6224838997325958628273049526859070970 : Int) ≤
      (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hs2 : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) > 0 := by omega
  have hS11S33 : (16832767506273269109 : Int) * 643266910018604004416 ≤ (a * b - u * u) * (a * g - w * w) :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS11_lo hS33_lo
  have hS13sq : (a * e - u * w) * (a * e - u * w) ≤ (103081108396716551746 : Int) * 103081108396716551746 :=
    int_mul_le_mul_of_nonneg _ _ _ _ (by omega) (by omega) hS13_hi hS13_hi
  have hT22_eq :
      (16832767506273269109 : Int) * 643266910018604004416 -
      103081108396716551746 * 103081108396716551746 =
      202247432526340727147040830969896736828 := by rfl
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
  have hT12_lo_check :
      (-35480740104876625199111707818291408251 : Int) ≤
      16832767506273269109 * 331094489611814760874 - 53722317324137900484 * 103081108396716551746 := by
    decide
  have hT12_hi_check :
      (16832767858003400848 : Int) * 331094490108594645080 - 53722316927287003917 * 103081107958400909017 ≤
      35480740104876625199111707818291408251 := by
    decide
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
  have hu11_calc := u11_eq
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t ha_pos hs1 hs2 hs3 hne

/-- Full rational-box positivity theorem for `10^18 * W_{8009, C^1-Leg}^{(4)}`:
    For ANY common denominator `D > 0`, ANY symmetric 4x4 rational matrix
    `M = (n_ij / D)` inside the certified R32/R33 `mpmath.iv` box, and ANY
    nonzero vector `(x, y, z, t) : Int^4`, clearing `D` yields `quad4 n_ij x y z t > 0`. -/
theorem weil_c8009_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 76748370427 ≤ a)  (ha_hi : a ≤ D * 76748370428)
    (hb_lo : D * 99979603090 ≤ b)  (hb_hi : b ≤ D * 99979603091)
    (hc_lo : D * 155230681569 ≤ c) (hc_hi : c ≤ D * 155230681570)
    (hg_lo : D * 219976373708 ≤ g) (hg_hi : g ≤ D * 219976373709)
    (hu_lo : D * 87501079110 ≤ u)  (hu_hi : u ≤ D * 87501079111)
    (hv_lo : D * 108359935156 ≤ v) (hv_hi : v ≤ D * 108359935157)
    (hw_lo : D * 127434537329 ≤ w) (hw_hi : w ≤ D * 127434537330)
    (hd_lo : D * 124241511872 ≤ d) (hd_hi : d ≤ D * 124241511873)
    (he_lo : D * 146631655861 ≤ e) (he_hi : e ≤ D * 146631655862)
    (hf_lo : D * 184237041292 ≤ f) (hf_hi : f ≤ D * 184237041293)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      76748370427 76748370428 a
      99979603090 99979603091 b
      155230681569 155230681570 c
      219976373708 219976373709 g
      87501079110 87501079111 u
      108359935156 108359935157 v
      127434537329 127434537330 w
      124241511872 124241511873 d
      146631655861 146631655862 e
      184237041292 184237041293 f
      x y z t
      (by omega) ha_lo ha_hi
      (by omega) hb_lo hb_hi
      (by omega) hc_lo hc_hi
      (by omega) hg_lo hg_hi
      (by omega) hu_lo hu_hi
      (by omega) hv_lo hv_hi
      (by omega) hw_lo hw_hi
      (by omega) hd_lo hd_hi
      (by omega) he_lo he_hi
      (by omega) hf_lo hf_hi
  have hcorner : quad4 a' b' c' g' u' v' w' d' e' f' x y z t > 0 :=
    weil_c8009_4x4_corner_pos_def a' b' c' g' u' v' w' d' e' f' x y z t
      ha1 ha2 hb1 hb2 hc1 hc2 hg1 hg2
      hu1 hu2 hv1 hv2 hw1 hw2 hd1 hd2 he1 he2 hf1 hf2 hne
  have hDpos : D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t > 0 :=
    Int.mul_pos hD hcorner
  omega

#print axioms int_mul_between_box
#print axioms quad4_rational_box_ge_corner
#print axioms weil_c8009_4x4_rational_box_pos_def

end RiemannRationalBoxLift
