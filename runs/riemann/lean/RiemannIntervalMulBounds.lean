/-
  runs/riemann/lean/RiemannIntervalMulBounds.lean
  Status: NEW_R40_PENDING_CI
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Pure Lean 4.36.0 Core (`Int` only, zero Mathlib) general sign-agnostic 4-corner
  interval multiplication and squaring enclosure lemmas. Directly closes the R39
  zero-crossing interval barrier (`lo < 0 < hi`) for future high-cutoff Schur
  complement certificates without case-by-case sign assumptions.
-/

namespace RiemannIntervalMulBounds

/-- Executable minimum of two integers (`Int` core, no Mathlib dependency). -/
def intMin (x y : Int) : Int := if x ≤ y then x else y

/-- Executable maximum of two integers (`Int` core, no Mathlib dependency). -/
def intMax (x y : Int) : Int := if x ≤ y then y else x

private theorem intMin_le_left (x y : Int) : intMin x y ≤ x := by
  unfold intMin
  split <;> omega

private theorem intMin_le_right (x y : Int) : intMin x y ≤ y := by
  unfold intMin
  split <;> omega

private theorem le_intMax_left (x y : Int) : x ≤ intMax x y := by
  unfold intMax
  split <;> omega

private theorem le_intMax_right (x y : Int) : y ≤ intMax x y := by
  unfold intMax
  split <;> omega

private theorem mul_le_mul_left_of_nonneg {c x y : Int}
    (hc : 0 ≤ c) (hxy : x ≤ y) : c * x ≤ c * y := by
  have h : 0 ≤ c * (y - x) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at h
  omega

private theorem mul_le_mul_right_of_nonneg {x y c : Int}
    (hxy : x ≤ y) (hc : 0 ≤ c) : x * c ≤ y * c := by
  have h : 0 ≤ (y - x) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h
  omega

private theorem mul_le_mul_left_of_nonpos {c x y : Int}
    (hc : c ≤ 0) (hxy : x ≤ y) : c * y ≤ c * x := by
  have h : 0 ≤ (-c) * (-(x - y)) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.neg_mul_neg] at h
  rw [Int.mul_sub] at h
  omega

private theorem mul_le_mul_right_of_nonpos {x y c : Int}
    (hxy : x ≤ y) (hc : c ≤ 0) : y * c ≤ x * c := by
  have h : 0 ≤ (-(x - y)) * (-c) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.neg_mul_neg] at h
  rw [Int.sub_mul] at h
  omega

private theorem min2_le_mul_right {c b_lo b b_hi : Int}
    (hb_lo : b_lo ≤ b) (hb_hi : b ≤ b_hi) :
    intMin (c * b_lo) (c * b_hi) ≤ c * b := by
  by_cases hc : 0 ≤ c
  · have h1 : intMin (c * b_lo) (c * b_hi) ≤ c * b_lo := intMin_le_left _ _
    have h2 : c * b_lo ≤ c * b := mul_le_mul_left_of_nonneg hc hb_lo
    omega
  · have h1 : intMin (c * b_lo) (c * b_hi) ≤ c * b_hi := intMin_le_right _ _
    have h2 : c * b_hi ≤ c * b := mul_le_mul_left_of_nonpos (by omega) hb_hi
    omega

private theorem mul_right_le_max2 {c b_lo b b_hi : Int}
    (hb_lo : b_lo ≤ b) (hb_hi : b ≤ b_hi) :
    c * b ≤ intMax (c * b_lo) (c * b_hi) := by
  by_cases hc : 0 ≤ c
  · have h1 : c * b ≤ c * b_hi := mul_le_mul_left_of_nonneg hc hb_hi
    have h2 : c * b_hi ≤ intMax (c * b_lo) (c * b_hi) := le_intMax_right _ _
    omega
  · have h1 : c * b ≤ c * b_lo := mul_le_mul_left_of_nonpos (by omega) hb_lo
    have h2 : c * b_lo ≤ intMax (c * b_lo) (c * b_hi) := le_intMax_left _ _
    omega

/-- Sign-agnostic 4-corner lower bound for interval multiplication (including `lo < 0 < hi`). -/
theorem int_mul_lower_ge_min4
    (a_lo a a_hi b_lo b b_hi : Int)
    (ha_lo : a_lo ≤ a) (ha_hi : a ≤ a_hi)
    (hb_lo : b_lo ≤ b) (hb_hi : b ≤ b_hi) :
    intMin (intMin (a_lo * b_lo) (a_lo * b_hi))
           (intMin (a_hi * b_lo) (a_hi * b_hi)) ≤ a * b := by
  by_cases hb : 0 ≤ b
  · have h1 : intMin (intMin (a_lo * b_lo) (a_lo * b_hi))
                     (intMin (a_hi * b_lo) (a_hi * b_hi))
        ≤ intMin (a_lo * b_lo) (a_lo * b_hi) := intMin_le_left _ _
    have h2 : intMin (a_lo * b_lo) (a_lo * b_hi) ≤ a_lo * b :=
      min2_le_mul_right hb_lo hb_hi
    have h3 : a_lo * b ≤ a * b :=
      mul_le_mul_right_of_nonneg ha_lo hb
    omega
  · have h1 : intMin (intMin (a_lo * b_lo) (a_lo * b_hi))
                     (intMin (a_hi * b_lo) (a_hi * b_hi))
        ≤ intMin (a_hi * b_lo) (a_hi * b_hi) := intMin_le_right _ _
    have h2 : intMin (a_hi * b_lo) (a_hi * b_hi) ≤ a_hi * b :=
      min2_le_mul_right hb_lo hb_hi
    have h3 : a_hi * b ≤ a * b :=
      mul_le_mul_right_of_nonpos ha_hi (by omega)
    omega

/-- Sign-agnostic 4-corner upper bound for interval multiplication (including `lo < 0 < hi`). -/
theorem int_mul_upper_le_max4
    (a_lo a a_hi b_lo b b_hi : Int)
    (ha_lo : a_lo ≤ a) (ha_hi : a ≤ a_hi)
    (hb_lo : b_lo ≤ b) (hb_hi : b ≤ b_hi) :
    a * b ≤ intMax (intMax (a_lo * b_lo) (a_lo * b_hi))
                   (intMax (a_hi * b_lo) (a_hi * b_hi)) := by
  by_cases hb : 0 ≤ b
  · have h1 : a * b ≤ a_hi * b :=
      mul_le_mul_right_of_nonneg ha_hi hb
    have h2 : a_hi * b ≤ intMax (a_hi * b_lo) (a_hi * b_hi) :=
      mul_right_le_max2 hb_lo hb_hi
    have h3 : intMax (a_hi * b_lo) (a_hi * b_hi)
        ≤ intMax (intMax (a_lo * b_lo) (a_lo * b_hi))
                 (intMax (a_hi * b_lo) (a_hi * b_hi)) := le_intMax_right _ _
    omega
  · have h1 : a * b ≤ a_lo * b :=
      mul_le_mul_right_of_nonpos ha_lo (by omega)
    have h2 : a_lo * b ≤ intMax (a_lo * b_lo) (a_lo * b_hi) :=
      mul_right_le_max2 hb_lo hb_hi
    have h3 : intMax (a_lo * b_lo) (a_lo * b_hi)
        ≤ intMax (intMax (a_lo * b_lo) (a_lo * b_hi))
                 (intMax (a_hi * b_lo) (a_hi * b_hi)) := le_intMax_left _ _
    omega

/-- Combined two-sided 4-corner enclosure for interval multiplication on arbitrary `Int` boxes. -/
theorem int_mul_bounds_box
    (a_lo a a_hi b_lo b b_hi : Int)
    (ha_lo : a_lo ≤ a) (ha_hi : a ≤ a_hi)
    (hb_lo : b_lo ≤ b) (hb_hi : b ≤ b_hi) :
    intMin (intMin (a_lo * b_lo) (a_lo * b_hi))
           (intMin (a_hi * b_lo) (a_hi * b_hi)) ≤ a * b ∧
    a * b ≤ intMax (intMax (a_lo * b_lo) (a_lo * b_hi))
                   (intMax (a_hi * b_lo) (a_hi * b_hi)) :=
  ⟨int_mul_lower_ge_min4 a_lo a a_hi b_lo b b_hi ha_lo ha_hi hb_lo hb_hi,
   int_mul_upper_le_max4 a_lo a a_hi b_lo b b_hi ha_lo ha_hi hb_lo hb_hi⟩

/-- Two-sided enclosure for squaring on any `Int` interval (including `lo < 0 < hi`). -/
theorem int_sq_bounds_box
    (a_lo a a_hi : Int)
    (ha_lo : a_lo ≤ a) (ha_hi : a ≤ a_hi) :
    0 ≤ a * a ∧ a * a ≤ intMax (a_lo * a_lo) (a_hi * a_hi) := by
  have hnonneg : 0 ≤ a * a := by
    by_cases ha : 0 ≤ a
    · exact Int.mul_nonneg ha ha
    · have hnn : 0 ≤ (-a) * (-a) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at hnn
      exact hnn
  have hupper : a * a ≤ intMax (a_lo * a_lo) (a_hi * a_hi) := by
    by_cases ha : 0 ≤ a
    · have h1 : a * a ≤ a_hi * a := mul_le_mul_right_of_nonneg ha_hi ha
      have h2 : a_hi * a ≤ a_hi * a_hi := mul_le_mul_left_of_nonneg (by omega) ha_hi
      have h3 : a_hi * a_hi ≤ intMax (a_lo * a_lo) (a_hi * a_hi) := le_intMax_right _ _
      omega
    · have h1 : a * a ≤ a_lo * a := mul_le_mul_right_of_nonpos ha_lo (by omega)
      have h2 : a_lo * a ≤ a_lo * a_lo := mul_le_mul_left_of_nonpos (by omega) ha_lo
      have h3 : a_lo * a_lo ≤ intMax (a_lo * a_lo) (a_hi * a_hi) := le_intMax_left _ _
      omega
  exact ⟨hnonneg, hupper⟩

#print axioms int_mul_lower_ge_min4
#print axioms int_mul_upper_le_max4
#print axioms int_mul_bounds_box
#print axioms int_sq_bounds_box

end RiemannIntervalMulBounds
