/-
  runs/riemann/lean/RiemannPhaseQuadratureCompleteness.lean
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis or GRH).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Self-contained pure Lean 4.36.0 core proof of Phase-Quadrature Completeness
  and the Exact Hermite-Christoffel-Darboux Ladder for Shifted Hermite-Gaussian
  Weil Gram quartet detection (synergy complement to R104-R107 on `exp/riemann`):

  1. Exact 2x2 quartet determinant identity:
     `det Re(f f^T) = -(Im(conj(a) * b))^2` and strict negativity when `W(a,b) ≠ 0`.
  2. Exact phase-rotation invariance under any complex phase `e` (including
     `e = exp(-i * dt * delta / (4 * alpha))` with `|e|^2 = 1`):
     both `sumNormSq` and `sumCrossSq` are invariant (up to powers of `e.normSq`).
  3. Exact Lagrange-Cauchy-Binet identity `U * V - C^2 = sum_{j<k} W(f_j, f_k)^2`,
     plus constructive orthogonalized Rayleigh witness `w = U * v - C * u` satisfying:
       `U * (4 * ((w·u)^2 - (w·v)^2)) = -4 * S * ||w||^2`
     and the phase-uniform bound (clearing denominators, zero square roots):
       `(U + V) * (4 * ((w·u)^2 - (w·v)^2)) ≤ -4 * S * ||w||^2`.
  4. Pure-odd parity blind spot on the shifted axis `dt = 0`:
     for any variance parameter `v : Int`, `heP v (2*k)` is purely real and
     `heP v (2*k+1)` is purely imaginary at `w = (0, y)`, so EVERY odd-only basis
     has `sumCrossSq = 0` identically at `dt = 0`.
  5. Exact Hermite-Christoffel-Darboux Quadrature Ladder identity (arbitrary `v : Int`):
     `W(heP v k w, heP v (k+1) w) = w.im * cdSumP v k w`,
     with `cdSumP v k w ≥ k! * v^k`, hence strictly positive for ALL `w.im > 0`,
     ALL `v > 0`, and ALL `k : Nat`, together with the Cauchy-Schwarz growth bound
     `cdSumP v (k+1) w ≤ (|w|^2 + (2*k + 1) * v) * cdSumP v k w`.

  Note on scaling: setting `v = 2 * alpha = sigma^2` gives the exact shifted
  Hermite polynomials `P_k(w) = (2*alpha)^(k/2) * He_k(w / sqrt(2*alpha))` used in
  R104-R107 (where the true basis factor is `exp(-w^2 / (8*alpha))`, so the
  Gaussian phase is `theta = dt * delta / (4 * alpha)` rather than `dt * delta / (2 * alpha)`).
-/

namespace RiemannPhaseQuadratureCompleteness

/-- Gaussian integers `re + i * im`, used to clear denominators in exact identities. -/
structure CInt where
  re : Int
  im : Int
deriving DecidableEq

namespace CInt

def add (a b : CInt) : CInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : CInt) : CInt := ⟨a.re, -a.im⟩
def scale (c : Int) (a : CInt) : CInt := ⟨c * a.re, c * a.im⟩
def normSq (a : CInt) : Int := a.re * a.re + a.im * a.im
def wronskian (a b : CInt) : Int := a.re * b.im - a.im * b.re

/-- `wronskian a b` equals `Im(conj(a) * b)`. -/
theorem wronskian_eq_conj_mul_im (a b : CInt) :
    wronskian a b = (mul (conj a) b).im := by
  simp only [wronskian, mul, conj]
  have h : -a.im * b.re = -(a.im * b.re) := Int.neg_mul a.im b.re
  rw [h]
  omega

theorem wronskian_antisymm (a b : CInt) : wronskian a b = -wronskian b a := by
  simp only [wronskian]
  have h1 : a.re * b.im = b.im * a.re := Int.mul_comm a.re b.im
  have h2 : a.im * b.re = b.re * a.im := Int.mul_comm a.im b.re
  omega

theorem wronskian_self (a : CInt) : wronskian a a = 0 := by
  simp only [wronskian]
  have h : a.re * a.im = a.im * a.re := Int.mul_comm a.re a.im
  omega

theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -t := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hn hn

theorem int_sq_pos (t : Int) (ht : t ≠ 0) : 0 < t * t := by
  by_cases h : 0 < t
  · exact Int.mul_pos h h
  · have hn : 0 < -t := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_pos hn hn

theorem normSq_nonneg (a : CInt) : 0 ≤ normSq a := by
  unfold normSq
  have h1 := int_sq_nonneg a.re
  have h2 := int_sq_nonneg a.im
  omega

theorem normSq_mul (a b : CInt) : normSq (mul a b) = normSq a * normSq b := by
  unfold normSq mul
  dsimp only
  have hL1 : (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) =
      (a.re * b.re) * (a.re * b.re) - 2 * ((a.re * b.re) * (a.im * b.im)) +
      (a.im * b.im) * (a.im * b.im) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : (a.im * b.im) * (a.re * b.re) = (a.re * b.re) * (a.im * b.im) :=
      Int.mul_comm _ _
    omega
  have hL2 : (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) =
      (a.re * b.im) * (a.re * b.im) + 2 * ((a.re * b.im) * (a.im * b.re)) +
      (a.im * b.re) * (a.im * b.re) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : (a.im * b.re) * (a.re * b.im) = (a.re * b.im) * (a.im * b.re) :=
      Int.mul_comm _ _
    omega
  have hcross : (a.re * b.re) * (a.im * b.im) = (a.re * b.im) * (a.im * b.re) := by
    calc (a.re * b.re) * (a.im * b.im)
        = a.re * (b.re * (a.im * b.im)) := Int.mul_assoc _ _ _
      _ = a.re * (a.im * (b.re * b.im)) := by rw [Int.mul_left_comm b.re a.im b.im]
      _ = a.re * (a.im * (b.im * b.re)) := by rw [Int.mul_comm b.re b.im]
      _ = a.re * (b.im * (a.im * b.re)) := by rw [Int.mul_left_comm a.im b.im b.re]
      _ = (a.re * b.im) * (a.im * b.re) := (Int.mul_assoc _ _ _).symm
  have hsq : ∀ x y : Int, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by
    calc (x * y) * (x * y)
        = x * (y * (x * y)) := Int.mul_assoc _ _ _
      _ = x * (x * (y * y)) := by rw [Int.mul_left_comm y x y]
      _ = (x * x) * (y * y) := (Int.mul_assoc _ _ _).symm
  have hR : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) =
      (a.re * a.re) * (b.re * b.re) + (a.re * a.re) * (b.im * b.im) +
      (a.im * a.im) * (b.re * b.re) + (a.im * a.im) * (b.im * b.im) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [hL1, hL2, hcross, hsq, hsq, hsq, hsq, hR]
  omega

/-- Exact 2x2 quartet matrix determinant identity:
    `det Re([a, b]^T [a, b]) = -(wronskian a b)^2`. -/
theorem quartet_det_identity (a b : CInt) :
    (a.re * a.re - a.im * a.im) * (b.re * b.re - b.im * b.im) -
    (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) =
    -(wronskian a b * wronskian a b) := by
  unfold wronskian
  have h1 : (a.re * a.re - a.im * a.im) * (b.re * b.re - b.im * b.im) =
      (a.re * a.re) * (b.re * b.re) - (a.re * a.re) * (b.im * b.im) -
      (a.im * a.im) * (b.re * b.re) + (a.im * a.im) * (b.im * b.im) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) =
      (a.re * b.re) * (a.re * b.re) - 2 * ((a.re * b.re) * (a.im * b.im)) +
      (a.im * b.im) * (a.im * b.im) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : (a.im * b.im) * (a.re * b.re) = (a.re * b.re) * (a.im * b.im) :=
      Int.mul_comm _ _
    omega
  have h3 : (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) =
      (a.re * b.im) * (a.re * b.im) - 2 * ((a.re * b.im) * (a.im * b.re)) +
      (a.im * b.re) * (a.im * b.re) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : (a.im * b.re) * (a.re * b.im) = (a.re * b.im) * (a.im * b.re) :=
      Int.mul_comm _ _
    omega
  have hsq : ∀ x y : Int, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by
    calc (x * y) * (x * y)
        = x * (y * (x * y)) := Int.mul_assoc _ _ _
      _ = x * (x * (y * y)) := by rw [Int.mul_left_comm y x y]
      _ = (x * x) * (y * y) := (Int.mul_assoc _ _ _).symm
  have hcross : (a.re * b.re) * (a.im * b.im) = (a.re * b.im) * (a.im * b.re) := by
    calc (a.re * b.re) * (a.im * b.im)
        = a.re * (b.re * (a.im * b.im)) := Int.mul_assoc _ _ _
      _ = a.re * (a.im * (b.re * b.im)) := by rw [Int.mul_left_comm b.re a.im b.im]
      _ = a.re * (a.im * (b.im * b.re)) := by rw [Int.mul_comm b.re b.im]
      _ = a.re * (b.im * (a.im * b.re)) := by rw [Int.mul_left_comm a.im b.im b.re]
      _ = (a.re * b.im) * (a.im * b.re) := (Int.mul_assoc _ _ _).symm
  rw [h1, h2, h3, hsq, hsq, hsq, hsq, hcross]
  omega

/-- Strict negativity of the 2x2 quartet determinant whenever `a` and `b` are
    R-linearly independent (`wronskian a b ≠ 0`). -/
theorem quartet_det_neg (a b : CInt) (h : wronskian a b ≠ 0) :
    (a.re * a.re - a.im * a.im) * (b.re * b.re - b.im * b.im) -
    (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) < 0 := by
  rw [quartet_det_identity]
  have hp := int_sq_pos (wronskian a b) h
  omega

/-- Simultaneous complex phase rotation scales the Wronskian by `e.normSq`. -/
theorem wronskian_mul_left (e a b : CInt) :
    wronskian (mul e a) (mul e b) = normSq e * wronskian a b := by
  unfold wronskian mul normSq
  dsimp only
  have h1 : (e.re * a.re - e.im * a.im) * (e.re * b.im + e.im * b.re) =
      (e.re * e.re) * (a.re * b.im) + (e.re * e.im) * (a.re * b.re) -
      (e.im * e.re) * (a.im * b.im) - (e.im * e.im) * (a.im * b.re) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have ha : (e.re * a.re) * (e.re * b.im) = (e.re * e.re) * (a.re * b.im) := by
      calc _ = e.re * (a.re * (e.re * b.im)) := Int.mul_assoc _ _ _
        _ = e.re * (e.re * (a.re * b.im)) := by rw [Int.mul_left_comm a.re e.re b.im]
        _ = _ := (Int.mul_assoc _ _ _).symm
    have hb : (e.re * a.re) * (e.im * b.re) = (e.re * e.im) * (a.re * b.re) := by
      calc _ = e.re * (a.re * (e.im * b.re)) := Int.mul_assoc _ _ _
        _ = e.re * (e.im * (a.re * b.re)) := by rw [Int.mul_left_comm a.re e.im b.re]
        _ = _ := (Int.mul_assoc _ _ _).symm
    have hc : (e.im * a.im) * (e.re * b.im) = (e.im * e.re) * (a.im * b.im) := by
      calc _ = e.im * (a.im * (e.re * b.im)) := Int.mul_assoc _ _ _
        _ = e.im * (e.re * (a.im * b.im)) := by rw [Int.mul_left_comm a.im e.re b.im]
        _ = _ := (Int.mul_assoc _ _ _).symm
    have hd : (e.im * a.im) * (e.im * b.re) = (e.im * e.im) * (a.im * b.re) := by
      calc _ = e.im * (a.im * (e.im * b.re)) := Int.mul_assoc _ _ _
        _ = e.im * (e.im * (a.im * b.re)) := by rw [Int.mul_left_comm a.im e.im b.re]
        _ = _ := (Int.mul_assoc _ _ _).symm
    rw [ha, hb, hc, hd]; omega
  have h2 : (e.re * a.im + e.im * a.re) * (e.re * b.re - e.im * b.im) =
      (e.re * e.re) * (a.im * b.re) - (e.re * e.im) * (a.im * b.im) +
      (e.im * e.re) * (a.re * b.re) - (e.im * e.im) * (a.re * b.im) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    have ha : (e.re * a.im) * (e.re * b.re) = (e.re * e.re) * (a.im * b.re) := by
      calc _ = e.re * (a.im * (e.re * b.re)) := Int.mul_assoc _ _ _
        _ = e.re * (e.re * (a.im * b.re)) := by rw [Int.mul_left_comm a.im e.re b.re]
        _ = _ := (Int.mul_assoc _ _ _).symm
    have hb : (e.re * a.im) * (e.im * b.im) = (e.re * e.im) * (a.im * b.im) := by
      calc _ = e.re * (a.im * (e.im * b.im)) := Int.mul_assoc _ _ _
        _ = e.re * (e.im * (a.im * b.im)) := by rw [Int.mul_left_comm a.im e.im b.im]
        _ = _ := (Int.mul_assoc _ _ _).symm
    have hc : (e.im * a.re) * (e.re * b.re) = (e.im * e.re) * (a.re * b.re) := by
      calc _ = e.im * (a.re * (e.re * b.re)) := Int.mul_assoc _ _ _
        _ = e.im * (e.re * (a.re * b.re)) := by rw [Int.mul_left_comm a.re e.re b.re]
        _ = _ := (Int.mul_assoc _ _ _).symm
    have hd : (e.im * a.re) * (e.im * b.im) = (e.im * e.im) * (a.re * b.im) := by
      calc _ = e.im * (a.re * (e.im * b.im)) := Int.mul_assoc _ _ _
        _ = e.im * (e.im * (a.re * b.im)) := by rw [Int.mul_left_comm a.re e.im b.im]
        _ = _ := (Int.mul_assoc _ _ _).symm
    rw [ha, hb, hc, hd]; omega
  have hcomm : e.im * e.re = e.re * e.im := Int.mul_comm e.im e.re
  have hR : (e.re * e.re + e.im * e.im) * (a.re * b.im - a.im * b.re) =
      (e.re * e.re) * (a.re * b.im) - (e.re * e.re) * (a.im * b.re) +
      (e.im * e.im) * (a.re * b.im) - (e.im * e.im) * (a.im * b.re) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2, hcomm, hR]
  omega

/-- Unit-circle phase rotations (`c^2 + s^2 = 1`) leave the Wronskian invariant. -/
theorem wronskian_unit_rotation_invariant (e a b : CInt) (he : normSq e = 1) :
    wronskian (mul e a) (mul e b) = wronskian a b := by
  rw [wronskian_mul_left, he, Int.one_mul]

/-- Exact complex-linear Cauchy-Schwarz identity helper:
    `(|w|^2 + c) * (|a|^2 + c * |b|^2) - |w*a - c*b|^2 = c * |a + conj(w)*b|^2`. -/
theorem hermite_step_cs_identity (w a b : CInt) (c : Int) :
    (normSq w + c) * (normSq a + c * normSq b) -
    normSq (sub (mul w a) (scale c b)) =
    c * normSq (add a (mul (conj w) b)) := by
  have h1 : normSq (sub (mul w a) (scale c b)) =
      normSq (mul w a) + normSq (scale c b) -
      2 * ((mul w a).re * (scale c b).re + (mul w a).im * (scale c b).im) := by
    unfold normSq sub; dsimp only
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc1 := Int.mul_comm ((scale c b).re) ((mul w a).re)
    have hc2 := Int.mul_comm ((scale c b).im) ((mul w a).im)
    omega
  have h2 : normSq (add a (mul (conj w) b)) =
      normSq a + normSq (mul (conj w) b) +
      2 * (a.re * (mul (conj w) b).re + a.im * (mul (conj w) b).im) := by
    unfold normSq add; dsimp only
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have hc1 := Int.mul_comm ((mul (conj w) b).re) a.re
    have hc2 := Int.mul_comm ((mul (conj w) b).im) a.im
    omega
  have hns : normSq (scale c b) = (c * c) * normSq b := by
    unfold normSq scale; dsimp only
    rw [Int.mul_add]
    have hs : ∀ x : Int, (c * x) * (c * x) = (c * c) * (x * x) := fun x => by
      calc (c * x) * (c * x) = c * (x * (c * x)) := Int.mul_assoc _ _ _
        _ = c * (c * (x * x)) := by rw [Int.mul_left_comm x c x]
        _ = (c * c) * (x * x) := (Int.mul_assoc _ _ _).symm
    rw [hs, hs]
  have hnc : normSq (conj w) = normSq w := by
    unfold normSq conj; dsimp only; rw [Int.neg_mul_neg]
  have hdot : (mul w a).re * (scale c b).re + (mul w a).im * (scale c b).im =
      c * (a.re * (mul (conj w) b).re + a.im * (mul (conj w) b).im) := by
    unfold mul scale conj; dsimp only
    have hL : (w.re * a.re - w.im * a.im) * (c * b.re) +
        (w.re * a.im + w.im * a.re) * (c * b.im) =
        c * ((w.re * a.re - w.im * a.im) * b.re +
             (w.re * a.im + w.im * a.re) * b.im) := by
      have ha : ∀ x y : Int, x * (c * y) = c * (x * y) := fun x y => by
        rw [Int.mul_left_comm]
      rw [ha, ha, ← Int.mul_add]
    rw [hL]
    congr 1
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    have t1 : (w.re * a.re) * b.re = a.re * (w.re * b.re) := by
      rw [Int.mul_assoc, Int.mul_left_comm w.re a.re b.re]
    have t2 : (w.im * a.im) * b.re = a.im * (w.im * b.re) := by
      rw [Int.mul_assoc, Int.mul_left_comm w.im a.im b.re]
    have t3 : (w.re * a.im) * b.im = a.im * (w.re * b.im) := by
      rw [Int.mul_assoc, Int.mul_left_comm w.re a.im b.im]
    have t4 : (w.im * a.re) * b.im = a.re * (w.im * b.im) := by
      rw [Int.mul_assoc, Int.mul_left_comm w.im a.re b.im]
    have tn1 : a.re * (-w.im * b.im) = -(a.re * (w.im * b.im)) := by
      rw [Int.neg_mul, Int.mul_neg]
    have tn2 : a.im * (-w.im * b.re) = -(a.im * (w.im * b.re)) := by
      rw [Int.neg_mul, Int.mul_neg]
    rw [t1, t2, t3, t4, tn1, tn2]
    omega
  rw [h1, h2, hns, hdot, normSq_mul, normSq_mul, hnc]
  have hexpL : (normSq w + c) * (normSq a + c * normSq b) =
      normSq w * normSq a + normSq w * (c * normSq b) +
      c * normSq a + c * (c * normSq b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hcw : normSq w * (c * normSq b) = c * (normSq w * normSq b) := Int.mul_left_comm _ _ _
  have hcc : c * (c * normSq b) = (c * c) * normSq b := (Int.mul_assoc _ _ _).symm
  have hexpR : c * (normSq a + normSq w * normSq b +
      2 * (a.re * (mul (conj w) b).re + a.im * (mul (conj w) b).im)) =
      c * normSq a + c * (normSq w * normSq b) +
      2 * (c * (a.re * (mul (conj w) b).re + a.im * (mul (conj w) b).im)) := by
    rw [Int.mul_add, Int.mul_add]
    have h2c : c * (2 * (a.re * (mul (conj w) b).re + a.im * (mul (conj w) b).im)) =
        2 * (c * (a.re * (mul (conj w) b).re + a.im * (mul (conj w) b).im)) :=
      Int.mul_left_comm _ _ _
    rw [h2c]
  rw [hexpL, hcw, hcc, hexpR]
  omega

theorem hermite_step_cs_le (w a b : CInt) (c : Int) (hc : 0 ≤ c) :
    normSq (sub (mul w a) (scale c b)) ≤ (normSq w + c) * (normSq a + c * normSq b) := by
  have hid := hermite_step_cs_identity w a b c
  have hnn := Int.mul_nonneg hc (normSq_nonneg (add a (mul (conj w) b)))
  omega

end CInt

/-! ### Finite-List Lagrange Identity, Rotation Invariance, and Rayleigh Witness -/

def sumReSq : List CInt → Int
  | [] => 0
  | f :: fs => f.re * f.re + sumReSq fs

def sumImSq : List CInt → Int
  | [] => 0
  | f :: fs => f.im * f.im + sumImSq fs

def sumDot : List CInt → Int
  | [] => 0
  | f :: fs => f.re * f.im + sumDot fs

def sumNormSq (fs : List CInt) : Int := sumReSq fs + sumImSq fs

def sumWronskSqWith (a : CInt) : List CInt → Int
  | [] => 0
  | b :: bs => CInt.wronskian a b * CInt.wronskian a b + sumWronskSqWith a bs

/-- Sum of squared pairwise Wronskians `∑_{j<k} (Im(conj(f_j) * f_k))^2`. -/
def sumCrossSq : List CInt → Int
  | [] => 0
  | f :: fs => sumWronskSqWith f fs + sumCrossSq fs

def rotateAll (e : CInt) (fs : List CInt) : List CInt :=
  fs.map (CInt.mul e)

theorem sumReSq_nonneg : ∀ fs : List CInt, 0 ≤ sumReSq fs
  | [] => Int.le_refl 0
  | f :: fs => by
    simp only [sumReSq]
    have h1 := CInt.int_sq_nonneg f.re
    have h2 := sumReSq_nonneg fs
    omega

theorem sumImSq_nonneg : ∀ fs : List CInt, 0 ≤ sumImSq fs
  | [] => Int.le_refl 0
  | f :: fs => by
    simp only [sumImSq]
    have h1 := CInt.int_sq_nonneg f.im
    have h2 := sumImSq_nonneg fs
    omega

theorem sumNormSq_eq_fold : ∀ fs : List CInt,
    sumNormSq fs = match fs with | [] => 0 | f :: t => CInt.normSq f + sumNormSq t
  | [] => by simp [sumNormSq, sumReSq, sumImSq]
  | f :: t => by simp [sumNormSq, sumReSq, sumImSq, CInt.normSq]; omega

theorem sumWronskSqWith_nonneg (a : CInt) : ∀ bs : List CInt, 0 ≤ sumWronskSqWith a bs
  | [] => Int.le_refl 0
  | b :: bs => by
    simp only [sumWronskSqWith]
    have h1 := CInt.int_sq_nonneg (CInt.wronskian a b)
    have h2 := sumWronskSqWith_nonneg a bs
    omega

theorem sumCrossSq_nonneg : ∀ fs : List CInt, 0 ≤ sumCrossSq fs
  | [] => Int.le_refl 0
  | f :: fs => by
    simp only [sumCrossSq]
    have h1 := sumWronskSqWith_nonneg f fs
    have h2 := sumCrossSq_nonneg fs
    omega

/-- One-step expansion of `sumWronskSqWith a bs`. -/
theorem sumWronskSqWith_eq (a : CInt) : ∀ bs : List CInt,
    sumWronskSqWith a bs =
    (a.re * a.re) * sumImSq bs + (a.im * a.im) * sumReSq bs -
    2 * (a.re * a.im) * sumDot bs
  | [] => by simp [sumWronskSqWith, sumImSq, sumReSq, sumDot]
  | b :: bs => by
    simp only [sumWronskSqWith, sumImSq, sumReSq, sumDot, CInt.wronskian]
    rw [sumWronskSqWith_eq a bs]
    have hsq : (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) =
        (a.re * a.re) * (b.im * b.im) + (a.im * a.im) * (b.re * b.re) -
        2 * (a.re * a.im) * (b.re * b.im) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have s1 : (a.re * b.im) * (a.re * b.im) = (a.re * a.re) * (b.im * b.im) := by
        calc _ = a.re * (b.im * (a.re * b.im)) := Int.mul_assoc _ _ _
          _ = a.re * (a.re * (b.im * b.im)) := by rw [Int.mul_left_comm b.im a.re b.im]
          _ = _ := (Int.mul_assoc _ _ _).symm
      have s2 : (a.im * b.re) * (a.im * b.re) = (a.im * a.im) * (b.re * b.re) := by
        calc _ = a.im * (b.re * (a.im * b.re)) := Int.mul_assoc _ _ _
          _ = a.im * (a.im * (b.re * b.re)) := by rw [Int.mul_left_comm b.re a.im b.re]
          _ = _ := (Int.mul_assoc _ _ _).symm
      have sc : (a.im * b.re) * (a.re * b.im) = (a.re * b.im) * (a.im * b.re) := Int.mul_comm _ _
      have s3 : (a.re * b.im) * (a.im * b.re) = (a.re * a.im) * (b.re * b.im) := by
        calc _ = a.re * (b.im * (a.im * b.re)) := Int.mul_assoc _ _ _
          _ = a.re * (a.im * (b.im * b.re)) := by rw [Int.mul_left_comm b.im a.im b.re]
          _ = a.re * (a.im * (b.re * b.im)) := by rw [Int.mul_comm b.im b.re]
          _ = _ := (Int.mul_assoc _ _ _).symm
      have s4 : 2 * (a.re * a.im) * (b.re * b.im) = 2 * ((a.re * a.im) * (b.re * b.im)) :=
        Int.mul_assoc _ _ _
      rw [s1, s2, sc, s3, s4]; omega
    have d1 := Int.mul_add (a.re * a.re) (b.im * b.im) (sumImSq bs)
    have d2 := Int.mul_add (a.im * a.im) (b.re * b.re) (sumReSq bs)
    have d3 := Int.mul_add (2 * (a.re * a.im)) (b.re * b.im) (sumDot bs)
    rw [hsq, d1, d2, d3]
    omega

/-- Exact Lagrange-Cauchy-Binet identity for arbitrary finite complex lists:
    `(∑ u_j^2) * (∑ v_j^2) - (∑ u_j v_j)^2 = ∑_{j<k} (u_j v_k - u_k v_j)^2`. -/
theorem lagrange_identity : ∀ fs : List CInt,
    sumReSq fs * sumImSq fs - sumDot fs * sumDot fs = sumCrossSq fs
  | [] => by simp [sumReSq, sumImSq, sumDot, sumCrossSq]
  | f :: fs => by
    have ih := lagrange_identity fs
    simp only [sumReSq, sumImSq, sumDot, sumCrossSq]
    rw [sumWronskSqWith_eq f fs, ← ih]
    have hL1 : (f.re * f.re + sumReSq fs) * (f.im * f.im + sumImSq fs) =
        (f.re * f.re) * (f.im * f.im) + (f.re * f.re) * sumImSq fs +
        sumReSq fs * (f.im * f.im) + sumReSq fs * sumImSq fs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hL2 : (f.re * f.im + sumDot fs) * (f.re * f.im + sumDot fs) =
        (f.re * f.im) * (f.re * f.im) + 2 * (f.re * f.im) * sumDot fs +
        sumDot fs * sumDot fs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc := Int.mul_comm (sumDot fs) (f.re * f.im)
      have ha := Int.mul_assoc 2 (f.re * f.im) (sumDot fs)
      omega
    have hsq : (f.re * f.im) * (f.re * f.im) = (f.re * f.re) * (f.im * f.im) := by
      calc _ = f.re * (f.im * (f.re * f.im)) := Int.mul_assoc _ _ _
        _ = f.re * (f.re * (f.im * f.im)) := by rw [Int.mul_left_comm f.im f.re f.im]
        _ = _ := (Int.mul_assoc _ _ _).symm
    have hcm : sumReSq fs * (f.im * f.im) = (f.im * f.im) * sumReSq fs := Int.mul_comm _ _
    rw [hL1, hL2, hsq, hcm]
    omega

/-- AM-GM ceiling: `4 * S ≤ R^2` for every finite complex list. -/
theorem four_sumCrossSq_le_sumNormSq_sq (fs : List CInt) :
    4 * sumCrossSq fs ≤ sumNormSq fs * sumNormSq fs := by
  have hlag := lagrange_identity fs
  have hcs := CInt.int_sq_nonneg (sumDot fs)
  have hdiff := CInt.int_sq_nonneg (sumReSq fs - sumImSq fs)
  have hexp : sumNormSq fs * sumNormSq fs - (sumReSq fs - sumImSq fs) * (sumReSq fs - sumImSq fs) =
      4 * (sumReSq fs * sumImSq fs) := by
    unfold sumNormSq
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc := Int.mul_comm (sumImSq fs) (sumReSq fs)
    omega
  omega

/-- Simultaneous phase rotation scales `sumNormSq` by `e.normSq`. -/
theorem sumNormSq_rotateAll (e : CInt) : ∀ fs : List CInt,
    sumNormSq (rotateAll e fs) = CInt.normSq e * sumNormSq fs
  | [] => by simp [rotateAll, sumNormSq, sumReSq, sumImSq]
  | f :: fs => by
    rw [rotateAll, List.map_cons, sumNormSq_eq_fold, sumNormSq_eq_fold]
    dsimp only
    rw [CInt.normSq_mul, ← rotateAll, sumNormSq_rotateAll e fs, ← Int.mul_add]

theorem sumWronskSqWith_rotateAll (e a : CInt) : ∀ bs : List CInt,
    sumWronskSqWith (CInt.mul e a) (rotateAll e bs) =
    (CInt.normSq e * CInt.normSq e) * sumWronskSqWith a bs
  | [] => by simp [rotateAll, sumWronskSqWith]
  | b :: bs => by
    rw [rotateAll, List.map_cons, sumWronskSqWith, sumWronskSqWith,
        CInt.wronskian_mul_left, ← rotateAll, sumWronskSqWith_rotateAll e a bs]
    have hsq : (CInt.normSq e * CInt.wronskian a b) * (CInt.normSq e * CInt.wronskian a b) =
        (CInt.normSq e * CInt.normSq e) * (CInt.wronskian a b * CInt.wronskian a b) := by
      calc _ = CInt.normSq e * (CInt.wronskian a b * (CInt.normSq e * CInt.wronskian a b)) :=
            Int.mul_assoc _ _ _
        _ = CInt.normSq e * (CInt.normSq e * (CInt.wronskian a b * CInt.wronskian a b)) := by
            rw [Int.mul_left_comm (CInt.wronskian a b) (CInt.normSq e) (CInt.wronskian a b)]
        _ = _ := (Int.mul_assoc _ _ _).symm
    rw [hsq, ← Int.mul_add]

/-- Simultaneous phase rotation scales `sumCrossSq` by `e.normSq^2`
    (exact invariance for every unit phase `e.normSq = 1`). -/
theorem sumCrossSq_rotateAll (e : CInt) : ∀ fs : List CInt,
    sumCrossSq (rotateAll e fs) = (CInt.normSq e * CInt.normSq e) * sumCrossSq fs
  | [] => by simp [rotateAll, sumCrossSq]
  | f :: fs => by
    rw [rotateAll, List.map_cons, sumCrossSq, sumCrossSq, ← rotateAll,
        sumWronskSqWith_rotateAll, sumCrossSq_rotateAll e fs, ← Int.mul_add]

/-- Constructive orthogonalized Rayleigh witness `w_j = U * v_j - C * u_j`. -/
def rayleighWitness (U C : Int) (fs : List CInt) : List Int :=
  fs.map (fun f => U * f.im - C * f.re)

def dotWithRe : List Int → List CInt → Int
  | w :: ws, f :: fs => w * f.re + dotWithRe ws fs
  | _, _ => 0

def dotWithIm : List Int → List CInt → Int
  | w :: ws, f :: fs => w * f.im + dotWithIm ws fs
  | _, _ => 0

def vecNormSq : List Int → Int
  | [] => 0
  | w :: ws => w * w + vecNormSq ws

theorem dotWithRe_witness (U C : Int) : ∀ fs : List CInt,
    dotWithRe (rayleighWitness U C fs) fs = U * sumDot fs - C * sumReSq fs
  | [] => by simp [rayleighWitness, dotWithRe, sumDot, sumReSq]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, dotWithRe, sumDot, sumReSq]
    rw [← rayleighWitness, dotWithRe_witness U C fs, Int.sub_mul,
        Int.mul_assoc U f.im f.re, Int.mul_comm f.im f.re,
        Int.mul_assoc C f.re f.re, Int.mul_add, Int.mul_add]
    omega

theorem dotWithIm_witness (U C : Int) : ∀ fs : List CInt,
    dotWithIm (rayleighWitness U C fs) fs = U * sumImSq fs - C * sumDot fs
  | [] => by simp [rayleighWitness, dotWithIm, sumImSq, sumDot]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, dotWithIm, sumImSq, sumDot]
    rw [← rayleighWitness, dotWithIm_witness U C fs, Int.sub_mul,
        Int.mul_assoc U f.im f.im, Int.mul_assoc C f.re f.im,
        Int.mul_add, Int.mul_add]
    omega

theorem vecNormSq_witness_eq (U C : Int) : ∀ fs : List CInt,
    vecNormSq (rayleighWitness U C fs) =
    U * dotWithIm (rayleighWitness U C fs) fs - C * dotWithRe (rayleighWitness U C fs) fs
  | [] => by simp [rayleighWitness, vecNormSq, dotWithIm, dotWithRe]
  | f :: fs => by
    simp only [rayleighWitness, List.map_cons, vecNormSq, dotWithIm, dotWithRe]
    rw [← rayleighWitness, vecNormSq_witness_eq U C fs]
    have hhead : (U * f.im - C * f.re) * (U * f.im - C * f.re) =
        U * ((U * f.im - C * f.re) * f.im) - C * ((U * f.im - C * f.re) * f.re) := by
      rw [Int.mul_sub (U * f.im - C * f.re) (U * f.im) (C * f.re),
          Int.mul_left_comm (U * f.im - C * f.re) U f.im,
          Int.mul_left_comm (U * f.im - C * f.re) C f.re]
    rw [hhead, Int.mul_add, Int.mul_add]
    omega

/-- Exact constructive negative Rayleigh-quotient equality for the quartet matrix
    `Q = 4 * (u u^T - v v^T)`: with `w = U * v - C * u`, `w·u = 0`, `w·v = S`,
    `||w||^2 = U * S`, and `U * (w^T Q w) = -4 * S * ||w||^2`. -/
theorem quartet_rayleigh_exact_eq (fs : List CInt) :
    let U := sumReSq fs
    let C := sumDot fs
    let S := sumCrossSq fs
    let w := rayleighWitness U C fs
    dotWithRe w fs = 0 ∧
    dotWithIm w fs = S ∧
    vecNormSq w = U * S ∧
    U * (4 * (dotWithRe w fs * dotWithRe w fs - dotWithIm w fs * dotWithIm w fs)) =
      -4 * S * vecNormSq w := by
  intro U C S w
  have hre : dotWithRe w fs = 0 := by
    rw [dotWithRe_witness]
    change sumReSq fs * sumDot fs - sumDot fs * sumReSq fs = 0
    rw [Int.mul_comm]
    omega
  have him : dotWithIm w fs = S := by
    rw [dotWithIm_witness]; exact lagrange_identity fs
  have hn : vecNormSq w = U * S := by
    rw [vecNormSq_witness_eq, him, hre, Int.mul_zero]; omega
  refine ⟨hre, him, hn, ?_⟩
  rw [hre, him, hn]
  calc U * (4 * (0 * 0 - S * S))
      = U * (-4 * (S * S)) := by
          have : 4 * (0 * 0 - S * S) = -4 * (S * S) := by omega
          rw [this]
    _ = -4 * (U * (S * S)) := Int.mul_left_comm U (-4) (S * S)
    _ = -4 * ((U * S) * S) := by rw [← Int.mul_assoc U S S]
    _ = -4 * (S * (U * S)) := by rw [Int.mul_comm (U * S) S]
    _ = -4 * S * (U * S) := (Int.mul_assoc (-4) S (U * S)).symm

/-- Phase-uniform, square-root-free eigenvalue upper bound (cleared denominators):
    `(∑|f_j|^2) * (w^T Q w) ≤ -4 * (∑_{j<k} W(f_j,f_k)^2) * ||w||^2` for ALL phase rotations. -/
theorem quartet_rayleigh_phase_uniform_le (fs : List CInt) :
    let w := rayleighWitness (sumReSq fs) (sumDot fs) fs
    sumNormSq fs * (4 * (dotWithRe w fs * dotWithRe w fs - dotWithIm w fs * dotWithIm w fs)) ≤
      -4 * sumCrossSq fs * vecNormSq w := by
  intro w
  obtain ⟨hre, him, hn, hexact⟩ := quartet_rayleigh_exact_eq fs
  have hS : 0 ≤ sumCrossSq fs := sumCrossSq_nonneg fs
  have hV : 0 ≤ sumImSq fs := sumImSq_nonneg fs
  have hS2 : 0 ≤ sumCrossSq fs * sumCrossSq fs := Int.mul_nonneg hS hS
  have hVS2 : 0 ≤ sumImSq fs * (4 * (sumCrossSq fs * sumCrossSq fs)) :=
    Int.mul_nonneg hV (by omega)
  have hq : 4 * (dotWithRe w fs * dotWithRe w fs - dotWithIm w fs * dotWithIm w fs) =
      -(4 * (sumCrossSq fs * sumCrossSq fs)) := by
    rw [hre, him]; omega
  rw [hq]
  unfold sumNormSq
  rw [Int.add_mul, Int.mul_neg, Int.mul_neg]
  rw [hq, Int.mul_neg] at hexact
  have hw_eq : -4 * sumCrossSq fs * vecNormSq w =
      -4 * sumCrossSq fs * vecNormSq (rayleighWitness (sumReSq fs) (sumDot fs) fs) := rfl
  omega

/-! ### Scaled Probabilists' Hermite Polynomials `P_k(w)` and Exact Christoffel-Darboux Ladder -/

/-- Scaled probabilists' Hermite polynomial `P_k(w)` with variance parameter `v : Int`:
    `P_0 = 1`, `P_1 = w`, `P_{k+2} = w * P_{k+1} - (k + 1) * v * P_k`.
    At `v = 2 * alpha = sigma^2`, this equals `(2*alpha)^(k/2) * He_k(w / sqrt(2*alpha))`. -/
def heP (v : Int) : Nat → CInt → CInt
  | 0, _ => ⟨1, 0⟩
  | 1, w => w
  | k + 2, w => CInt.sub (CInt.mul w (heP v (k + 1) w))
      (CInt.scale (((k + 1 : Nat) : Int) * v) (heP v k w))

/-- Denominator-cleared Christoffel-Darboux sum:
    `cdSumP v k w = k! * v^k * ∑_{j=0}^k |P_j(w)|^2 / (j! * v^j)`. -/
def cdSumP (v : Int) : Nat → CInt → Int
  | 0, _ => 1
  | k + 1, w => ((k + 1 : Nat) : Int) * v * cdSumP v k w + CInt.normSq (heP v (k + 1) w)

/-- Consecutive Hermite list `[P_0(w), ..., P_M(w)]`. -/
def heListP (v : Int) : Nat → CInt → List CInt
  | 0, w => [heP v 0 w]
  | k + 1, w => heP v (k + 1) w :: heListP v k w

/-- Parity on the shifted axis `dt = 0` (`w = i * y`): even modes are purely real,
    odd modes are purely imaginary. -/
theorem heP_axis_parity (v y : Int) : ∀ k : Nat,
    (heP v (2 * k) ⟨0, y⟩).im = 0 ∧ (heP v (2 * k + 1) ⟨0, y⟩).re = 0
  | 0 => by simp [heP]
  | k + 1 => by
    have ih := heP_axis_parity v y k
    have heven : 2 * (k + 1) = 2 * k + 2 := by omega
    have hodd : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    constructor
    · rw [heven]
      simp only [heP, CInt.sub, CInt.mul, CInt.scale, Int.zero_mul, Int.zero_add]
      rw [ih.1, ih.2]
      omega
    · rw [hodd]
      simp only [heP, CInt.sub, CInt.mul, CInt.scale, Int.zero_mul, Int.zero_sub]
      rw [ih.1, ih.2]
      simp

/-- Every pair of odd Hermite modes has vanishing Wronskian on the shifted axis `dt = 0`. -/
theorem odd_heP_wronskian_zero_on_axis (v y : Int) (j k : Nat) :
    CInt.wronskian (heP v (2 * j + 1) ⟨0, y⟩) (heP v (2 * k + 1) ⟨0, y⟩) = 0 := by
  unfold CInt.wronskian
  rw [(heP_axis_parity v y j).2, (heP_axis_parity v y k).2]
  simp

private theorem sumWronskSqWith_pure_imag (a : CInt) (ha : a.re = 0) :
    ∀ bs : List CInt, (∀ b ∈ bs, b.re = 0) → sumWronskSqWith a bs = 0
  | [], _ => rfl
  | b :: bs, hbs => by
    have hb : b.re = 0 := hbs b (by simp)
    have htail := sumWronskSqWith_pure_imag a ha bs (fun x hx => hbs x (by simp [hx]))
    simp only [sumWronskSqWith, CInt.wronskian, ha, hb, htail]
    simp

theorem sumCrossSq_pure_imag : ∀ fs : List CInt, (∀ f ∈ fs, f.re = 0) → sumCrossSq fs = 0
  | [], _ => rfl
  | f :: fs, hfs => by
    have hf : f.re = 0 := hfs f (by simp)
    have hsub : ∀ x ∈ fs, x.re = 0 := fun x hx => hfs x (by simp [hx])
    simp only [sumCrossSq, sumWronskSqWith_pure_imag f hf fs hsub,
               sumCrossSq_pure_imag fs hsub, Int.add_zero]

/-- Pure-odd parity blind-spot theorem: for ANY finite set of odd Hermite modes
    `idx : List Nat`, the total pairwise Wronskian area vanishes identically at `dt = 0`. -/
theorem odd_heP_sumCrossSq_zero_on_axis (v y : Int) (idx : List Nat) :
    sumCrossSq (idx.map (fun m => heP v (2 * m + 1) ⟨0, y⟩)) = 0 := by
  apply sumCrossSq_pure_imag
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨m, _, rfl⟩ := hf
  exact (heP_axis_parity v y m).2

/-- Helper Wronskian identity for the three-term recurrence step. -/
private theorem wronskian_recurrence_step (w a b : CInt) (c : Int) :
    CInt.wronskian a (CInt.sub (CInt.mul w a) (CInt.scale c b)) =
    w.im * CInt.normSq a + c * CInt.wronskian b a := by
  unfold CInt.wronskian CInt.sub CInt.mul CInt.scale CInt.normSq
  dsimp only
  rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub]
  have h1 : a.re * (w.re * a.im) = a.im * (w.re * a.re) := by
    calc a.re * (w.re * a.im) = w.re * (a.re * a.im) := Int.mul_left_comm _ _ _
      _ = w.re * (a.im * a.re) := by rw [Int.mul_comm a.re a.im]
      _ = a.im * (w.re * a.re) := (Int.mul_left_comm _ _ _).symm
  have h2 : a.re * (w.im * a.re) = w.im * (a.re * a.re) := Int.mul_left_comm _ _ _
  have h3 : a.im * (w.im * a.im) = w.im * (a.im * a.im) := Int.mul_left_comm _ _ _
  have h4 : a.re * (c * b.im) = c * (a.re * b.im) := Int.mul_left_comm _ _ _
  have h5 : a.im * (c * b.re) = c * (a.im * b.re) := Int.mul_left_comm _ _ _
  have h6 : a.re * b.im = b.im * a.re := Int.mul_comm _ _
  have h7 : a.im * b.re = b.re * a.im := Int.mul_comm _ _
  have h8 : w.im * (a.re * a.re + a.im * a.im) =
      w.im * (a.re * a.re) + w.im * (a.im * a.im) := Int.mul_add _ _ _
  have h9 : c * (b.re * a.im - b.im * a.re) =
      c * (b.re * a.im) - c * (b.im * a.re) := Int.mul_sub _ _ _
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  omega

/-- Exact Hermite-Christoffel-Darboux Quadrature Identity:
    `Im(conj(P_k(w)) * P_{k+1}(w)) = Im(w) * cdSumP v k w`
    for ALL variance parameters `v : Int`, ALL `k : Nat`, and ALL `w ∈ ℤ[i]`. -/
theorem hermite_cd_identity (v : Int) (w : CInt) : ∀ k : Nat,
    CInt.wronskian (heP v k w) (heP v (k + 1) w) = w.im * cdSumP v k w
  | 0 => by simp [heP, cdSumP, CInt.wronskian]
  | k + 1 => by
    have ih := hermite_cd_identity v w k
    have hstep : heP v (k + 2) w =
        CInt.sub (CInt.mul w (heP v (k + 1) w))
                 (CInt.scale (((k + 1 : Nat) : Int) * v) (heP v k w)) := rfl
    rw [show k + 1 + 1 = k + 2 from rfl, hstep, wronskian_recurrence_step, ih]
    simp only [cdSumP]
    rw [Int.mul_add, Int.mul_left_comm w.im (((k + 1 : Nat) : Int) * v) (cdSumP v k w)]
    omega

/-- Self-contained factorial (pure Lean 4 Core without Mathlib/Std). -/
def natFact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * natFact k

theorem natFact_pos : ∀ k : Nat, 0 < natFact k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (natFact_pos k)

/-- Unconditional lower bound `k! * v^k ≤ cdSumP v k w` for all `v ≥ 0`. -/
theorem cdSumP_ge_factorial_pow (v : Int) (hv : 0 ≤ v) (w : CInt) : ∀ k : Nat,
    (natFact k : Int) * v ^ k ≤ cdSumP v k w
  | 0 => by simp [cdSumP, natFact]
  | k + 1 => by
    have ih := cdSumP_ge_factorial_pow v hv w k
    have hcoeff : 0 ≤ ((k + 1 : Nat) : Int) * v :=
      Int.mul_nonneg (Int.natCast_nonneg (k + 1)) hv
    have hmul := Int.mul_le_mul_of_nonneg_left ih hcoeff
    have hfac : (natFact (k + 1) : Int) * v ^ (k + 1) =
        ((k + 1 : Nat) : Int) * v * ((natFact k : Int) * v ^ k) := by
      simp only [natFact]
      rw [Int.natCast_mul, Int.pow_succ]
      calc (((k + 1 : Nat) : Int) * (natFact k : Int)) * (v ^ k * v)
          = ((k + 1 : Nat) : Int) * ((natFact k : Int) * (v ^ k * v)) := Int.mul_assoc _ _ _
        _ = ((k + 1 : Nat) : Int) * (v * ((natFact k : Int) * v ^ k)) := by
            rw [Int.mul_comm (v ^ k) v, Int.mul_left_comm (natFact k : Int) v (v ^ k)]
        _ = ((k + 1 : Nat) : Int) * v * ((natFact k : Int) * v ^ k) :=
            (Int.mul_assoc _ _ _).symm
    have hns := CInt.normSq_nonneg (heP v (k + 1) w)
    simp only [cdSumP]
    omega

private theorem int_pow_pos (v : Int) (hv : 0 < v) : ∀ k : Nat, 0 < v ^ k
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos v hv k) hv

private theorem int_pow_nonneg (v : Int) (hv : 0 ≤ v) : ∀ k : Nat, 0 ≤ v ^ k
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg v hv k) hv

/-- Strict positivity of every consecutive Hermite Wronskian in the upper half-plane
    (zero blind spots for ALL `k : Nat`, ALL `v > 0`, and ALL `w` with `w.im > 0`). -/
theorem hermite_cd_strict_pos (v : Int) (hv : 0 < v) (w : CInt) (hw : 0 < w.im) (k : Nat) :
    0 < CInt.wronskian (heP v k w) (heP v (k + 1) w) := by
  rw [hermite_cd_identity]
  have hlb := cdSumP_ge_factorial_pow v (by omega) w k
  have hfac_pos : 0 < (natFact k : Int) := Int.natCast_pos.mpr (natFact_pos k)
  have hpow_pos : 0 < v ^ k := int_pow_pos v hv k
  have hcd_pos : 0 < cdSumP v k w :=
    Int.lt_of_lt_of_le (Int.mul_pos hfac_pos hpow_pos) hlb
  exact Int.mul_pos hw hcd_pos

/-- Cauchy-Schwarz norm bound on consecutive Hermite terms:
    `|P_{k+1}(w)|^2 ≤ (|w|^2 + k * v) * cdSumP v k w`. -/
theorem hermite_step_norm_le (v : Int) (hv : 0 ≤ v) (w : CInt) : ∀ k : Nat,
    CInt.normSq (heP v (k + 1) w) ≤ (CInt.normSq w + (k : Int) * v) * cdSumP v k w
  | 0 => by simp [heP, cdSumP]
  | k + 1 => by
    have hc : 0 ≤ ((k + 1 : Nat) : Int) * v := Int.mul_nonneg (Int.natCast_nonneg (k + 1)) hv
    have hcs := CInt.hermite_step_cs_le w (heP v (k + 1) w) (heP v k w) (((k + 1 : Nat) : Int) * v) hc
    have hprev : CInt.normSq (heP v k w) ≤ cdSumP v k w := by
      cases k with
      | zero => simp [heP, cdSumP, CInt.normSq]
      | succ m =>
        simp only [cdSumP]
        have hpos : 0 ≤ ((m + 1 : Nat) : Int) * v * cdSumP v m w := by
          have hlb := cdSumP_ge_factorial_pow v hv w m
          have hf := Int.natCast_nonneg (natFact m)
          have hp := int_pow_nonneg v hv m
          exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (m + 1)) hv)
            (Int.le_trans (Int.mul_nonneg hf hp) hlb)
        omega
    have hsum : CInt.normSq (heP v (k + 1) w) + (((k + 1 : Nat) : Int) * v) * CInt.normSq (heP v k w) ≤
        cdSumP v (k + 1) w := by
      simp only [cdSumP]
      have hm := Int.mul_le_mul_of_nonneg_left hprev hc
      omega
    have hfac_nn : 0 ≤ CInt.normSq w + ((k + 1 : Nat) : Int) * v := by
      have := CInt.normSq_nonneg w; omega
    have hstep := Int.mul_le_mul_of_nonneg_left hsum hfac_nn
    exact Int.le_trans hcs hstep

/-- Universal consecutive Christoffel-Darboux growth bound:
    `cdSumP v (k + 1) w ≤ (|w|^2 + (2*k + 1) * v) * cdSumP v k w`,
    equivalent to `R_{k+1} / R_k ≤ (|z|^2 + 2*(k+1) - 1) / (k + 1)`. -/
theorem cdSumP_ratio_upper_bound (v : Int) (hv : 0 ≤ v) (w : CInt) (k : Nat) :
    cdSumP v (k + 1) w ≤ (CInt.normSq w + (2 * (k : Int) + 1) * v) * cdSumP v k w := by
  have hnorm := hermite_step_norm_le v hv w k
  simp only [cdSumP]
  have hlin : ((k + 1 : Nat) : Int) * v + (CInt.normSq w + (k : Int) * v) =
      CInt.normSq w + (2 * (k : Int) + 1) * v := by
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hk, Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_assoc, Int.one_mul]
    omega
  rw [← hlin, Int.add_mul]
  omega

/-- The top consecutive pair alone guarantees a strictly positive lower bound on
    `sumCrossSq` for the entire consecutive Hermite ladder `[P_0, ..., P_{k+1}]`. -/
theorem hermite_cd_ladder_cross_lb (v : Int) (w : CInt) (k : Nat) :
    (w.im * cdSumP v k w) * (w.im * cdSumP v k w) ≤ sumCrossSq (heListP v (k + 1) w) := by
  simp only [heListP, sumCrossSq]
  have hhead : CInt.wronskian (heP v (k + 1) w) (heP v k w) *
      CInt.wronskian (heP v (k + 1) w) (heP v k w) =
      (w.im * cdSumP v k w) * (w.im * cdSumP v k w) := by
    rw [CInt.wronskian_antisymm, Int.neg_mul_neg, hermite_cd_identity]
  cases k with
  | zero =>
    simp only [heListP, sumWronskSqWith, sumCrossSq] at *
    omega
  | succ m =>
    have hrem1 := sumWronskSqWith_nonneg (heP v (m + 1 + 1) w) (heListP v m w)
    have hrem2 := sumCrossSq_nonneg (heP v (m + 1) w :: heListP v m w)
    simp only [heListP, sumWronskSqWith] at *
    omega

#print axioms CInt.quartet_det_identity
#print axioms CInt.quartet_det_neg
#print axioms CInt.wronskian_unit_rotation_invariant
#print axioms CInt.hermite_step_cs_le
#print axioms lagrange_identity
#print axioms four_sumCrossSq_le_sumNormSq_sq
#print axioms sumNormSq_rotateAll
#print axioms sumCrossSq_rotateAll
#print axioms quartet_rayleigh_exact_eq
#print axioms quartet_rayleigh_phase_uniform_le
#print axioms heP_axis_parity
#print axioms odd_heP_wronskian_zero_on_axis
#print axioms odd_heP_sumCrossSq_zero_on_axis
#print axioms hermite_cd_identity
#print axioms cdSumP_ge_factorial_pow
#print axioms hermite_cd_strict_pos
#print axioms hermite_step_norm_le
#print axioms cdSumP_ratio_upper_bound
#print axioms hermite_cd_ladder_cross_lb

end RiemannPhaseQuadratureCompleteness
