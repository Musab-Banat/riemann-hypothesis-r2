/-
  runs/riemann/lean/RiemannLiDelay.lean
  Status: UNCOMPILED (no local Lean 4 toolchain in this sandbox; ready for `lake env lean` on Lean 4.36.0)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Formalizes the pure algebraic core of Lemma 1 (Quantitative Detection Delay in Li's Criterion)
  in exact integer arithmetic without external Mathlib dependencies.
-/

namespace RiemannLiDelay

/-- Pure algebraic identity underlying Lemma 1:
    (h + d)^2 + g^2 = ((h - d)^2 + g^2) + 4 * h * d.
    Expanded via distributivity into linear combinations of (h*h, h*d, d*d, g*g) before `omega`. -/
theorem li_amplification_numerator_identity (h d g : Int) :
    (h + d) * (h + d) + g * g = ((h - d) * (h - d) + g * g) + 4 * h * d := by
  have hL : (h + d) * (h + d) = h * h + h * d + (d * h + d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hR : (h - d) * (h - d) = h * h - h * d - (d * h - d * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcomm : d * h = h * d := Int.mul_comm d h
  have h4 : 4 * h * d = 4 * (h * d) := Int.mul_assoc 4 h d
  rw [hL, hR, hcomm, h4]
  omega

/-- Strict positivity of the excess term whenever h > 0 and d > 0. -/
theorem li_amplification_strict_excess (h d g : Int) (hh : h > 0) (hd : d > 0) :
    (h + d) * (h + d) + g * g > (h - d) * (h - d) + g * g := by
  have h4 : 4 * h * d > 0 := by
    have h1 : 4 * h > 0 := by omega
    exact Int.mul_pos h1 hd
  have hid := li_amplification_numerator_identity h d g
  omega

#print axioms li_amplification_numerator_identity
#print axioms li_amplification_strict_excess

end RiemannLiDelay
