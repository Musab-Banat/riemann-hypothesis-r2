/-
  runs/riemann/lean/RiemannWeilC53Cert2x2.lean
  Status: UNCOMPILED_PENDING_CI (no local Lean 4 toolchain in this sandbox; ready for GitHub Actions CI on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Concrete integer-scaled (S = 10^11) 2x2 positivity certificate for the compact time-domain
  C^1 Hann Weil Gram submatrix W_{53}^{(2)} (23 prime powers, L = 0.5*log(53)), backed by
  outward-rounded mpmath.iv two-region analytic series enclosures (R16, entry width < 1e-35):
    - a = S * W_{0,0} >= 78839
    - c = S * W_{1,1} >= 86698
    - -82653 <= b = S * W_{0,1} <= 82653
    - Certified lower determinant bound: 78839 * 86698 - 82653^2 = 3665213 > 0.
-/

namespace RiemannWeilC53Cert2x2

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

private theorem sylvester_2x2_quadratic_identity (a b c x y : Int) :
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

/-- Concrete certified lower determinant bound for `10^11 * W_{53}^{(2)}`. -/
theorem weil_c53_2x2_det_lower_bound :
    (78839 : Int) * 86698 - 82653 * 82653 = 3665213 := by
  omega

/-- Concrete certified strict positive-definiteness of any symmetric 2x2 matrix
    lying inside the R16 `mpmath.iv`-certified enclosure of `10^11 * W_{53}^{(2)}`. -/
theorem weil_c53_2x2_pos_def_certified (a b c x y : Int)
    (ha : (78839 : Int) ≤ a)
    (hc : (86698 : Int) ≤ c)
    (hblo : (-82653 : Int) ≤ b)
    (hbhi : b ≤ 82653)
    (hne : x ≠ 0 ∨ y ≠ 0) :
    a * (x * x) + 2 * (b * (x * y)) + c * (y * y) > 0 := by
  have ha_pos : a > 0 := by omega
  have hmul : (78839 : Int) * 86698 ≤ a * c :=
    int_mul_le_mul_of_nonneg 78839 a 86698 c (by omega) (by omega) ha hc
  have hsq : b * b ≤ (82653 : Int) * 82653 := int_sq_le_sq_of_abs_le b 82653 hblo hbhi
  have hlb : (78839 : Int) * 86698 - 82653 * 82653 = 3665213 := weil_c53_2x2_det_lower_bound
  have hdet : a * c - b * b > 0 := by omega
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      cases hne with
      | inl h => exact h
      | inr h => exact False.elim (h rfl)
    have hx2 : x * x > 0 := int_sq_pos x hx
    have hax2 : a * (x * x) > 0 := Int.mul_pos ha_pos hx2
    simp only [Int.mul_zero, Int.add_zero]
    exact hax2
  · have hy2 : y * y > 0 := int_sq_pos y hy
    have hterm2 : (a * c - b * b) * (y * y) > 0 := Int.mul_pos hdet hy2
    have hterm1 : (a * x + b * y) * (a * x + b * y) ≥ 0 := int_sq_nonneg (a * x + b * y)
    have haQ : a * (a * (x * x) + 2 * (b * (x * y)) + c * (y * y)) > 0 := by
      rw [sylvester_2x2_quadratic_identity]
      omega
    by_cases hQ : a * (x * x) + 2 * (b * (x * y)) + c * (y * y) > 0
    · exact hQ
    · have hnegQ : -(a * (x * x) + 2 * (b * (x * y)) + c * (y * y)) ≥ 0 := by omega
      have hprod : a * (-(a * (x * x) + 2 * (b * (x * y)) + c * (y * y))) ≥ 0 :=
        Int.mul_nonneg (by omega) hnegQ
      rw [Int.mul_neg] at hprod
      omega

#print axioms weil_c53_2x2_det_lower_bound
#print axioms weil_c53_2x2_pos_def_certified

end RiemannWeilC53Cert2x2
