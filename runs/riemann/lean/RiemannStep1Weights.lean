/-
  runs/riemann/lean/RiemannStep1Weights.lean
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Formalizes the pure algebraic core of Step 1 quadratic-character weights
  in `lsernau/grh-lean` (separating χ_K(p^k) from χ_K(p) for prime powers,
  addressing Red-Team audit 2026-12-24 on `769^2, 881^2, 1231^2`):
  1. For any `chi ∈ {-1, 0, 1}` and any exponent `k : Nat`, `chi^k ∈ {-1, 0, 1}`.
  2. For an inert base prime (`chi = -1`), `chi^(2*m) = 1` (even power) while
     `chi^(2*m + 1) = -1` (odd power) — separating `χ_K(p^2)` from `χ_K(p)`.
  3. Therefore `step1_prime_power_weight_nonneg`: for any `logW ≥ 0`,
     `logW * (1 - chi^k) ≥ 0`, and for an inert prime square (`chi = -1, k = 2`),
     the weight vanishes (`0`) while the base prime remains inert (`chi = -1`).
-/

namespace RiemannStep1Weights

/-- A quadratic character value lies in `{-1, 0, 1}`. -/
def IsQuadChar (χ : Int) : Prop :=
  χ = -1 ∨ χ = 0 ∨ χ = 1

/-- Powers of a quadratic character value remain in `{-1, 0, 1}`. -/
theorem isQuadChar_pow (χ : Int) (hχ : IsQuadChar χ) : ∀ k : Nat, IsQuadChar (χ ^ k)
  | 0 => Or.inr (Or.inr (by simp))
  | k + 1 => by
    have ih := isQuadChar_pow χ hχ k
    rw [Int.pow_succ]
    rcases hχ with rfl | rfl | rfl <;> rcases ih with h | h | h
    · exact Or.inr (Or.inr (by rw [h]; decide))
    · exact Or.inr (Or.inl (by rw [h]; decide))
    · exact Or.inl (by rw [h]; decide)
    · exact Or.inr (Or.inl (by rw [h]; decide))
    · exact Or.inr (Or.inl (by rw [h]; decide))
    · exact Or.inr (Or.inl (by rw [h]; decide))
    · exact Or.inl (by rw [h]; decide)
    · exact Or.inr (Or.inl (by rw [h]; decide))
    · exact Or.inr (Or.inr (by rw [h]; decide))

/-- For an inert base prime (`χ = -1`), even powers satisfy `χ^(2*m) = 1`. -/
theorem inert_even_pow_eq_one (m : Nat) : ((-1 : Int) ^ (2 * m)) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h, Int.pow_succ, Int.pow_succ, ih]
    decide

/-- For an inert base prime (`χ = -1`), odd powers satisfy `χ^(2*m+1) = -1`. -/
theorem inert_odd_pow_eq_neg_one (m : Nat) : ((-1 : Int) ^ (2 * m + 1)) = -1 := by
  rw [Int.pow_succ, inert_even_pow_eq_one m]
  decide

/-- Separating `χ_K(p^2)` from `χ_K(p)` for an inert prime (`χ = -1`):
    the prime square evaluates to `+1` while the base prime evaluates to `-1`. -/
theorem inert_square_vs_base (χ : Int) (h_inert : χ = -1) :
    χ = -1 ∧ χ ^ 2 = 1 := by
  subst h_inert
  exact ⟨rfl, by decide⟩

/-- Non-negativity of the Step 1 prime-power weight `logW * (1 - χ^k) ≥ 0`
    whenever `logW ≥ 0` and `χ ∈ {-1, 0, 1}`, for every exponent `k : Nat`. -/
theorem step1_prime_power_weight_nonneg (logW χ : Int) (k : Nat)
    (hlog : 0 ≤ logW) (hχ : IsQuadChar χ) :
    0 ≤ logW * (1 - χ ^ k) := by
  have hk := isQuadChar_pow χ hχ k
  have hfac : 0 ≤ 1 - χ ^ k := by
    rcases hk with h | h | h <;> simp [h]
  exact Int.mul_nonneg hlog hfac

#print axioms isQuadChar_pow
#print axioms inert_even_pow_eq_one
#print axioms inert_odd_pow_eq_neg_one
#print axioms inert_square_vs_base
#print axioms step1_prime_power_weight_nonneg

end RiemannStep1Weights
