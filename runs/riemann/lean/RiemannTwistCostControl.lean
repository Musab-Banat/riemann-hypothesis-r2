/-
  runs/riemann/lean/RiemannTwistCostControl.lean
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Formalizes the pure algebraic core of Act 3 (Main-Amount Cancellation,
  `covolume_add_index_nonneg` Bridge, and Anticyclotomic Twist Cost Control
  matching `r74_height_product_twist_audit.json` & `lsernau/grh-lean`):
  1. `main_amount_cancellation`: exact cancellation of `h_main` between the
     upper bound (`Theorem A+B`) and lower bound (`Theorem C`).
  2. `fit_twist_eliminates_linear_floor`: a uniform Selmer cap `C_sha` beats
     linear denominator growth `c_bad * m` whenever `C_sha < c_bad * m`.
  3. `tower_gain_beats_threshold`: dividing `m * rem ≤ C_tot < m * B` by tower
     depth `m > 0` strictly forces `rem < B`.
  4. `covolume_index_nonneg_bridge`: integer bridge from `0 ≤ c + 2 * δ + n * b`
     and `c ≤ h_main - m * rem` to `m * rem ≤ h_main + 2 * δ + n * b`.
  5. `covolume_index_nonneg_h_main_cancelled` (Red-Team R155 fix): cancels `h_main`
     explicitly via `c = U - h_main` and `U ≤ h_main - m * rem + E_up`, yielding
     `m * rem ≤ E_up + 2 * δ + n * b` with zero `h_main` leakage on the RHS.
  6. `covolume_h_main_cancelled_beats_threshold` (Red-Team R155 fix): combines
     exact `h_main` cancellation with tower division `m > 0` to conclude `rem < B`
     independently of `h_main`.
-/

namespace RiemannTwistCostControl

/-- Exact cancellation of the shared main term `h_main` between upper (`Theorem A+B`)
    and lower (`Theorem C`) covolume bounds. -/
theorem main_amount_cancellation (U h_main m rem E_up E_lo : Int)
    (h_up : U ≤ h_main - m * rem + E_up)
    (h_lo : h_main - E_lo ≤ U) :
    m * rem ≤ E_up + E_lo := by
  omega

/-- A single anticyclotomic twist with uniform Selmer cap `C_sha` strictly beats
    uncontrolled linear denominator growth `c_bad * m` once `C_sha < c_bad * m`. -/
theorem fit_twist_eliminates_linear_floor (C_fixed C_sha c_bad m : Int)
    (h_beat : C_sha < c_bad * m) :
    C_fixed + C_sha < C_fixed + c_bad * m ∧
    (C_fixed + c_bad * m) - (C_fixed + C_sha) = c_bad * m - C_sha := by
  omega

/-- Dividing the tower inequality `m * rem ≤ C_tot < m * B` by `m > 0` forces `rem < B`. -/
theorem tower_gain_beats_threshold (m rem C_tot B : Int)
    (hm : 0 < m) (hbound : m * rem ≤ C_tot) (hbudget : C_tot < m * B) :
    rem < B := by
  have hlt : m * rem < m * B := Int.lt_of_le_of_lt hbound hbudget
  if h : rem < B then
    exact h
  else
    have hge : B ≤ rem := by omega
    have hmul : m * B ≤ m * rem := Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega

/-- Integer bridge from the slope inequality `0 ≤ c + 2 * δ + n * b`
    (`covolume_add_index_nonneg`) and upper bound `c ≤ h_main - m * rem`. -/
theorem covolume_index_nonneg_bridge (c δ n b h_main m rem : Int)
    (h_nonneg : 0 ≤ c + 2 * δ + n * b)
    (h_up : c ≤ h_main - m * rem) :
    m * rem ≤ h_main + 2 * δ + n * b := by
  omega

/-- Red-Team R155 fix for `h_main` leakage: when the normalized covolume defect is
    `c = U - h_main` and `U ≤ h_main - m * rem + E_up`, `h_main` cancels identically
    from `0 ≤ c + 2 * δ + n * b`, leaving `m * rem ≤ E_up + 2 * δ + n * b`. -/
theorem covolume_index_nonneg_h_main_cancelled (c U δ n b h_main m rem E_up : Int)
    (h_nonneg : 0 ≤ c + 2 * δ + n * b)
    (h_split : c = U - h_main)
    (h_up : U ≤ h_main - m * rem + E_up) :
    m * rem ≤ E_up + 2 * δ + n * b := by
  omega

/-- End-to-end `h_main`-independent threshold bridge: once `h_main` is cancelled and
    the remaining error budget satisfies `E_up + 2 * δ + n * b < m * B` with `m > 0`,
    we obtain `rem < B` with zero dependence on `h_main`. -/
theorem covolume_h_main_cancelled_beats_threshold (c U δ n b h_main m rem E_up B : Int)
    (hm : 0 < m)
    (h_nonneg : 0 ≤ c + 2 * δ + n * b)
    (h_split : c = U - h_main)
    (h_up : U ≤ h_main - m * rem + E_up)
    (hbudget : E_up + 2 * δ + n * b < m * B) :
    rem < B :=
  tower_gain_beats_threshold m rem (E_up + 2 * δ + n * b) B hm
    (covolume_index_nonneg_h_main_cancelled c U δ n b h_main m rem E_up h_nonneg h_split h_up)
    hbudget

#print axioms main_amount_cancellation
#print axioms fit_twist_eliminates_linear_floor
#print axioms tower_gain_beats_threshold
#print axioms covolume_index_nonneg_bridge
#print axioms covolume_index_nonneg_h_main_cancelled
#print axioms covolume_h_main_cancelled_beats_threshold

end RiemannTwistCostControl
