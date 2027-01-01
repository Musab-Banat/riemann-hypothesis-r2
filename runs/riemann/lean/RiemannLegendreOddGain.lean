/-
  runs/riemann/lean/RiemannLegendreOddGain.lean
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Formalizes the pure algebraic core of Act 2 (Height-2 Formal Group
  Odd-Legendre Divisibility Surplus at Inert Primes in `lsernau/grh-lean`):
  1. `fullLegendreSum p a k = oddLegendreSum p a k + evenLegendreSum p a k`
     (exact split of Legendre's `v_p(a!)` into odd powers preserved by height-2
     Lubin-Tate vs even powers consumed by `l_2(X)` denominators).
  2. `odd_step_ge_even_step`: `a / p^(2*j+2) ≤ a / p^(2*j+1)` via `Nat.div_div_eq_div_mul`.
  3. `oddLegendreSum_ge_evenLegendreSum`: `evenLegendreSum p a k ≤ oddLegendreSum p a k`
     for all `p a k : Nat` (the surviving height-2 divisibility is always ≥ half of `v_p(a!)`).
  4. `odd_legendre_rate_exceeds_half`: for every `p ≥ 2`, `p + 1 < 2 * p` and
     `(p + 1) * (p - 1) = p * p - 1`, encoding `p / (p^2 - 1) > 1 / (2 * (p - 1))`.
-/

namespace RiemannLegendreOddGain

/-- Sum of `⌊a / p^(2*j+1)⌋` for `j = 0, ..., k - 1` (odd-exponent Legendre part). -/
def oddLegendreSum (p a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => oddLegendreSum p a k + a / p ^ (2 * k + 1)

/-- Sum of `⌊a / p^(2*j+2)⌋` for `j = 0, ..., k - 1` (even-exponent Legendre part). -/
def evenLegendreSum (p a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => evenLegendreSum p a k + a / p ^ (2 * k + 2)

/-- Full Legendre partial sum over paired odd+even exponents `j = 0, ..., k - 1`. -/
def fullLegendreSum (p a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => fullLegendreSum p a k + (a / p ^ (2 * k + 1) + a / p ^ (2 * k + 2))

/-- Exact decomposition of paired Legendre partial sums into odd and even parts. -/
theorem fullLegendreSum_eq_odd_add_even (p a : Nat) :
    ∀ k : Nat, fullLegendreSum p a k = oddLegendreSum p a k + evenLegendreSum p a k
  | 0 => rfl
  | k + 1 => by
    have ih := fullLegendreSum_eq_odd_add_even p a k
    simp only [fullLegendreSum, oddLegendreSum, evenLegendreSum, ih]
    omega

/-- Dividing by `m * p` never exceeds dividing by `m`. -/
theorem div_mul_le_div (a m p : Nat) : a / (m * p) ≤ a / m := by
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_le_self (a / m) p

/-- Each odd-power Legendre term dominates its paired even-power term. -/
theorem odd_step_ge_even_step (p a j : Nat) :
    a / p ^ (2 * j + 2) ≤ a / p ^ (2 * j + 1) := by
  rw [Nat.pow_succ]
  exact div_mul_le_div a (p ^ (2 * j + 1)) p

/-- The odd-exponent Legendre sum always dominates the even-exponent sum. -/
theorem oddLegendreSum_ge_evenLegendreSum (p a : Nat) :
    ∀ k : Nat, evenLegendreSum p a k ≤ oddLegendreSum p a k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := oddLegendreSum_ge_evenLegendreSum p a k
    have hstep := odd_step_ge_even_step p a k
    simp only [oddLegendreSum, evenLegendreSum]
    omega

/-- Integer core of the asymptotic rate inequality `p / (p^2 - 1) > 1 / (2 * (p - 1))`
    for every prime `p ≥ 2`. -/
theorem odd_legendre_rate_exceeds_half (p : Int) (hp : 2 ≤ p) :
    p + 1 < 2 * p ∧ (p + 1) * (p - 1) = p * p - 1 := by
  refine ⟨by omega, ?_⟩
  have h1 : (p + 1) * (p - 1) = p * (p - 1) + 1 * (p - 1) := Int.add_mul p 1 (p - 1)
  have h2 : p * (p - 1) = p * p - p * 1 := Int.mul_sub p p 1
  rw [h1, h2]
  omega

#print axioms fullLegendreSum_eq_odd_add_even
#print axioms div_mul_le_div
#print axioms odd_step_ge_even_step
#print axioms oddLegendreSum_ge_evenLegendreSum
#print axioms odd_legendre_rate_exceeds_half

end RiemannLegendreOddGain
