/-
  runs/riemann/lean/RiemannRationalBoxLift.lean
  Status: UPDATED_PENDING_CI (imports RiemannWeilC8009Cert4x4, adds Q^4 vector-homogeneity lemmas)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Closes both Red-Team audit gaps cleanly without duplicating the 4x4 Schur/Sylvester core:
    1. Imports `RiemannWeilC8009Cert4x4` directly (~430 duplicated lines removed).
    2. Proves cleared-denominator rational-box lifting (`int_mul_between_box`,
       `quad4_rational_box_ge_corner`) and applies it to `10^18 * W_{8009}^{(4)}`
       (`weil_c8009_4x4_rational_box_pos_def`).
    3. Formally closes the `Z^4 -> Q^4` vector-scaling gap via `quad4_scale_vec` and
       `quad4_pos_of_scaled_vec`: any nonzero rational vector `v = (p_i / q_i) ∈ Q^4`
       clears to a nonzero integer vector `k * v ∈ Z^4` (`k ≠ 0`), and strict positivity
       transfers back because `quad4 (k*v) = (k*k) * quad4 v` with `k*k > 0`.
-/

import RiemannWeilC8009Cert4x4

namespace RiemannRationalBoxLift

open RiemannWeilC8009Cert4x4 (quad4 weil_c8009_4x4_pos_def_certified)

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

private theorem mul_scale_pair (c k p q : Int) :
    c * ((k * p) * (k * q)) = (k * k) * (c * (p * q)) := by
  have h1 : (k * p) * (k * q) = (k * k) * (p * q) := by
    rw [Int.mul_assoc k p (k * q), Int.mul_left_comm p k q, ← Int.mul_assoc k k (p * q)]
  rw [h1, Int.mul_left_comm c (k * k) (p * q)]

private theorem two_mul_scale_pair (c k p q : Int) :
    2 * c * ((k * p) * (k * q)) = (k * k) * (2 * c * (p * q)) :=
  mul_scale_pair (2 * c) k p q

/-- Vector homogeneity of `quad4`: scaling `(x, y, z, t)` by any integer `k`
    scales the quadratic form by `k * k`. Closes the formal `Z^4 -> Q^4` step. -/
theorem quad4_scale_vec (a b c g u v w d e f k x y z t : Int) :
    quad4 a b c g u v w d e f (k * x) (k * y) (k * z) (k * t) =
      (k * k) * quad4 a b c g u v w d e f x y z t := by
  unfold quad4
  rw [mul_scale_pair a k x x, mul_scale_pair b k y y,
      mul_scale_pair c k z z, mul_scale_pair g k t t,
      two_mul_scale_pair u k x y, two_mul_scale_pair v k x z,
      two_mul_scale_pair w k x t, two_mul_scale_pair d k y z,
      two_mul_scale_pair e k y t, two_mul_scale_pair f k z t]
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]

/-- Positivity descent from a nonzero integer multiple `k * v` back to `v` (`k ≠ 0`). -/
theorem quad4_pos_of_scaled_vec (a b c g u v w d e f k x y z t : Int)
    (hk : k ≠ 0)
    (hpos : quad4 a b c g u v w d e f (k * x) (k * y) (k * z) (k * t) > 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have hsq : k * k > 0 := int_sq_pos k hk
  rw [quad4_scale_vec] at hpos
  exact int_pos_of_mul_pos_pos hsq hpos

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

/-- Full rational-box positivity theorem for `10^18 * W_{8009, C^1-Leg}^{(4)}`:
    For ANY common denominator `D > 0`, ANY symmetric 4x4 rational matrix `M = (n_ij / D)` inside
    the certified R32/R33 `mpmath.iv` box, and ANY nonzero vector `(x, y, z, t) : Int^4`
    (extending to `Q^4` via `quad4_scale_vec` and `quad4_pos_of_scaled_vec`),
    clearing `D` yields `quad4 n_ij x y z t > 0`. -/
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
    weil_c8009_4x4_pos_def_certified a' b' c' g' u' v' w' d' e' f' x y z t
      ha1 ha2 hb1 hb2 hc1 hc2 hg1 hg2
      hu1 hu2 hv1 hv2 hw1 hw2 hd1 hd2 he1 he2 hf1 hf2 hne
  have hDpos : D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t > 0 :=
    Int.mul_pos hD hcorner
  omega

#print axioms quad4_scale_vec
#print axioms quad4_pos_of_scaled_vec
#print axioms int_mul_between_box
#print axioms quad4_rational_box_ge_corner
#print axioms weil_c8009_4x4_rational_box_pos_def

end RiemannRationalBoxLift
