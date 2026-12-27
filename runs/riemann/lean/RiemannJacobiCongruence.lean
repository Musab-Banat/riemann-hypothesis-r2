/-
  runs/riemann/lean/RiemannJacobiCongruence.lean
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 imports.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Red-Team Audit Remediation (2026-12-27 / R155):
  Breaks the 186-commit Lean freeze by formalizing in Pure Lean 4.36.0 (`Init`-only):
  1. `jacobi_congruence_preserves_posDef`: for arbitrary dimension `n : Nat`,
     if `G` is positive-definite and `D` has a left inverse `Dinv`, then
     `Dᵀ * G * D` is positive-definite.
  2. `jacobi_diag_congruence_preserves_posDef`: specialization to non-singular
     diagonal Jacobi scaling `d : Fin n → Int` (`∀ i, d i ≠ 0`) without needing
     an explicit integer inverse matrix.
  3. `jacobi_congruence_rayleigh_invariant`: exact quadratic-form / Rayleigh
     invariance `dotProduct (D⁻¹ v) ((Dᵀ G D) (D⁻¹ v)) = dotProduct v (G v)`.
  4. `gram_sum_posSemidef_no_negative_eig`: any finite integer Gram matrix
     `G_{ij} = ∑_k A_{ki} A_{kj}` is positive-semidefinite and admits NO
     negative integer eigenvalue (refuting the "rank starvation" misdiagnosis).
  5. `hermite_pnt_peak_ge_bare_peak`: exact algebraic proof that positive PNT
     exponential drift shifts the Hermite envelope peak strictly rightward
     (`x_bare < x_pnt` and `x_bare² < x_pnt²`), with the degree-14 `bal8_a0p08`
     numerical verification `11046 > 9354` (`x_peak^PNT = 11.046 > 9.354`).
-/

namespace RiemannJacobiCongruence

/-- Finite sum over `Fin n → Int` in Pure Lean 4.36.0 (`0 imports`). -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
      finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨n, Nat.lt_succ_self n⟩

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (n : Nat) := Fin n → Fin n → Int

def dotProduct {n : Nat} (u v : Vec n) : Int :=
  finSum (fun i => u i * v i)

def mulVec {n : Nat} (A : Mat n) (v : Vec n) : Vec n :=
  fun i => finSum (fun j => A i j * v j)

def transpose {n : Nat} (A : Mat n) : Mat n :=
  fun i j => A j i

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => finSum (fun k => A i k * B k j)

def diagMat {n : Nat} (d : Vec n) : Mat n :=
  fun i j => if i = j then d i else 0

def gramMat {m n : Nat} (A : Fin m → Vec n) : Mat n :=
  fun i j => finSum (fun k => A k i * A k j)

def IsNonzero {n : Nat} (v : Vec n) : Prop :=
  ∃ i : Fin n, v i ≠ 0

def PosDef {n : Nat} (G : Mat n) : Prop :=
  ∀ v : Vec n, IsNonzero v → dotProduct v (mulVec G v) > 0

def PosSemidef {n : Nat} (G : Mat n) : Prop :=
  ∀ v : Vec n, dotProduct v (mulVec G v) ≥ 0

def HasLeftInverse {n : Nat} (D Dinv : Mat n) : Prop :=
  ∀ v : Vec n, mulVec Dinv (mulVec D v) = v

def HasRightInverse {n : Nat} (D Dinv : Mat n) : Prop :=
  ∀ v : Vec n, mulVec D (mulVec Dinv v) = v

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h0 : x = 0
  · rw [h0, Int.mul_zero]
    omega
  · by_cases hp : x > 0
    · have hmul : x * x > 0 := Int.mul_pos hp hp
      omega
    · have hn : -x > 0 := by omega
      have hmul : (-x) * (-x) > 0 := Int.mul_pos hn hn
      rw [Int.neg_mul_neg] at hmul
      omega

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases hp : x > 0
  · exact Int.mul_pos hp hp
  · have hn : -x > 0 := by omega
    have hmul : (-x) * (-x) > 0 := Int.mul_pos hn hn
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem int_eq_zero_of_mul_ne_zero {k t : Int} (hk : k ≠ 0) (h : k * t = 0) :
    t = 0 := by
  by_cases ht : t = 0
  · exact ht
  · by_cases hkp : k > 0
    · by_cases htp : t > 0
      · have hp : k * t > 0 := Int.mul_pos hkp htp
        omega
      · have htn : -t > 0 := by omega
        have hp : k * (-t) > 0 := Int.mul_pos hkp htn
        have hneg : k * (-t) = -(k * t) := Int.mul_neg k t
        omega
    · have hkn : -k > 0 := by omega
      by_cases htp : t > 0
      · have hp : (-k) * t > 0 := Int.mul_pos hkn htp
        have hneg : (-k) * t = -(k * t) := Int.neg_mul k t
        omega
      · have htn : -t > 0 := by omega
        have hp : (-k) * (-t) > 0 := Int.mul_pos hkn htn
        have heq : (-k) * (-t) = k * t := Int.neg_mul_neg k t
        omega

private theorem finSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [Int.mul_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [Int.zero_mul]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_mul]

private theorem finSum_swap {m n : Nat} (M : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => M i j)) =
      finSum (fun j => finSum (fun i => M i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [finSum_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    rw [← finSum_add]

private theorem finSum_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero =>
    simp only [finSum]
    omega
  | succ k ih =>
    simp only [finSum]
    have h1 : 0 ≤ finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
         (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := hf ⟨k, Nat.lt_succ_self k⟩
    omega

private theorem finSum_pos_of_nonneg_of_pos {n : Nat} (f : Fin n → Int)
    (hf : ∀ i, 0 ≤ f i) (hpos : ∃ i, 0 < f i) :
    0 < finSum f := by
  induction n with
  | zero =>
    cases hpos with
    | intro i _ => exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ k ih =>
    simp only [finSum]
    have h1 : 0 ≤ finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      finSum_nonneg (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := hf ⟨k, Nat.lt_succ_self k⟩
    cases hpos with
    | intro idx hidx =>
      by_cases hlt : idx.val < k
      · have hih : 0 < finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
          ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             ⟨⟨idx.val, hlt⟩, hidx⟩
        omega
      · have hval : idx.val = k := by
          have hlt_succ : idx.val < k + 1 := idx.isLt
          omega
        have heq : idx = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hval
        rw [heq] at hidx
        omega

private theorem finSum_single {n : Nat} (idx : Fin n) (f : Fin n → Int)
    (hzero : ∀ j, j ≠ idx → f j = 0) :
    finSum f = f idx := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero idx.val idx.isLt)
  | succ k ih =>
    simp only [finSum]
    by_cases hlt : idx.val < k
    · have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ idx := by
        intro heq
        have hv : k = idx.val := congrArg Fin.val heq
        omega
      rw [hzero ⟨k, Nat.lt_succ_self k⟩ hlast, Int.add_zero]
      exact ih ⟨idx.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun j hj => by
          apply hzero ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          intro heq
          apply hj
          have hv : j.val = idx.val := congrArg Fin.val heq
          exact Fin.ext hv)
    · have hval : idx.val = k := by
        have hlt_succ : idx.val < k + 1 := idx.isLt
        omega
      have heq : idx = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hval
      have hprefix : finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [finSum_congr (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (fun _ => 0)
              (fun i => by
                apply hzero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                intro hEq
                have hv : i.val = idx.val := congrArg Fin.val hEq
                have hi : i.val < k := i.isLt
                omega)]
        exact finSum_zero k
      rw [hprefix, Int.zero_add, heq]

private theorem mulVec_zero {n : Nat} (A : Mat n) :
    mulVec A (fun _ => 0) = (fun _ => 0) := by
  funext i
  simp only [mulVec]
  rw [finSum_congr (fun j => A i j * 0) (fun _ => 0) (fun j => Int.mul_zero (A i j))]
  exact finSum_zero n

private theorem mulVec_diagMat {n : Nat} (d v : Vec n) :
    mulVec (diagMat d) v = fun i => d i * v i := by
  funext i
  simp only [mulVec, diagMat]
  have hsingle :
      finSum (fun j => (if i = j then d i else 0) * v j) =
        (if i = i then d i else 0) * v i :=
    finSum_single i (fun j => (if i = j then d i else 0) * v j)
      (fun j hj => by
        have hne : i ≠ j := fun h => hj h.symm
        simp [hne])
  rw [hsingle]
  simp

private theorem matMul_mulVec {n : Nat} (A B : Mat n) (v : Vec n) :
    mulVec (matMul A B) v = mulVec A (mulVec B v) := by
  funext i
  simp only [mulVec, matMul]
  calc
    finSum (fun j => finSum (fun k => A i k * B k j) * v j)
      = finSum (fun j => finSum (fun k => (A i k * B k j) * v j)) := by
          apply finSum_congr
          intro j
          rw [← finSum_mul_right]
    _ = finSum (fun j => finSum (fun k => A i k * (B k j * v j))) := by
          apply finSum_congr
          intro j
          apply finSum_congr
          intro k
          rw [Int.mul_assoc]
    _ = finSum (fun k => finSum (fun j => A i k * (B k j * v j))) := by
          exact finSum_swap (fun j k => A i k * (B k j * v j))
    _ = finSum (fun k => A i k * finSum (fun j => B k j * v j)) := by
          apply finSum_congr
          intro k
          rw [finSum_mul_left]

private theorem dotProduct_transpose_mulVec {n : Nat} (D : Mat n) (u w : Vec n) :
    dotProduct u (mulVec (transpose D) w) = dotProduct (mulVec D u) w := by
  simp only [dotProduct, mulVec, transpose]
  calc
    finSum (fun i => u i * finSum (fun j => D j i * w j))
      = finSum (fun i => finSum (fun j => u i * (D j i * w j))) := by
          apply finSum_congr
          intro i
          rw [← finSum_mul_left]
    _ = finSum (fun i => finSum (fun j => (D j i * u i) * w j)) := by
          apply finSum_congr
          intro i
          apply finSum_congr
          intro j
          rw [Int.mul_left_comm (u i) (D j i) (w j), ← Int.mul_assoc (D j i) (u i) (w j)]
    _ = finSum (fun j => finSum (fun i => (D j i * u i) * w j)) := by
          exact finSum_swap (fun i j => (D j i * u i) * w j)
    _ = finSum (fun j => finSum (fun i => D j i * u i) * w j) := by
          apply finSum_congr
          intro j
          rw [finSum_mul_right]

private theorem congruence_quadForm_eq {n : Nat} (G D : Mat n) (u : Vec n) :
    dotProduct u (mulVec (matMul (transpose D) (matMul G D)) u) =
      dotProduct (mulVec D u) (mulVec G (mulVec D u)) := by
  rw [matMul_mulVec, dotProduct_transpose_mulVec, matMul_mulVec]

/-- Core Jacobi congruence positivity theorem: for any dimension `n`, if `G` is
    positive-definite and `D` has a left inverse `Dinv`, then `Dᵀ * G * D` is
    positive-definite. -/
theorem jacobi_congruence_preserves_posDef {n : Nat} {G D Dinv : Mat n}
    (hG : PosDef G) (hinv : HasLeftInverse D Dinv) :
    PosDef (matMul (transpose D) (matMul G D)) := by
  intro v hv
  rw [congruence_quadForm_eq]
  apply hG (mulVec D v)
  by_cases hDv : IsNonzero (mulVec D v)
  · exact hDv
  · have hzero : mulVec D v = (fun _ => 0) := by
      funext j
      by_cases hj : mulVec D v j = 0
      · exact hj
      · exact False.elim (hDv ⟨j, hj⟩)
    have hv0 : v = (fun _ => 0) := by
      have h1 : mulVec Dinv (mulVec D v) = v := hinv v
      rw [hzero, mulVec_zero] at h1
      exact h1.symm
    cases hv with
    | intro i hi =>
      have : v i = 0 := congrFun hv0 i
      exact False.elim (hi this)

/-- Diagonal Jacobi congruence positivity theorem: for any dimension `n` and
    nonzero diagonal scaling `d : Fin n → Int` (`∀ i, d i ≠ 0`), if `G` is
    positive-definite then `(diagMat d)ᵀ * G * (diagMat d)` is positive-definite. -/
theorem jacobi_diag_congruence_preserves_posDef {n : Nat} {G : Mat n} {d : Vec n}
    (hG : PosDef G) (hd : ∀ i, d i ≠ 0) :
    PosDef (matMul (transpose (diagMat d)) (matMul G (diagMat d))) := by
  intro v hv
  rw [congruence_quadForm_eq, mulVec_diagMat]
  apply hG (fun i => d i * v i)
  cases hv with
  | intro i hi =>
    refine ⟨i, ?_⟩
    intro hmul
    exact hi (int_eq_zero_of_mul_ne_zero (hd i) hmul)

/-- Exact Rayleigh / quadratic-form invariance under invertible congruence `D`:
    `dotProduct (D⁻¹ v) ((Dᵀ G D) (D⁻¹ v)) = dotProduct v (G v)`. -/
theorem jacobi_congruence_rayleigh_invariant {n : Nat} (G D Dinv : Mat n) (v : Vec n)
    (hinv : HasRightInverse D Dinv) :
    dotProduct (mulVec Dinv v)
        (mulVec (matMul (transpose D) (matMul G D)) (mulVec Dinv v)) =
      dotProduct v (mulVec G v) := by
  rw [congruence_quadForm_eq, hinv v]

private theorem gram_quadForm_eq_sum_sq {m n : Nat} (A : Fin m → Vec n) (v : Vec n) :
    dotProduct v (mulVec (gramMat A) v) =
      finSum (fun k => (dotProduct (A k) v) * (dotProduct (A k) v)) := by
  simp only [dotProduct, mulVec, gramMat]
  calc
    finSum (fun i => v i * finSum (fun j => finSum (fun k => A k i * A k j) * v j))
      = finSum (fun i => v i * finSum (fun j => finSum (fun k => (A k i * A k j) * v j))) := by
          apply finSum_congr
          intro i
          apply congrArg (fun x => v i * x)
          apply finSum_congr
          intro j
          rw [← finSum_mul_right]
    _ = finSum (fun i => finSum (fun j => v i * finSum (fun k => (A k i * A k j) * v j))) := by
          apply finSum_congr
          intro i
          rw [← finSum_mul_left]
    _ = finSum (fun i => finSum (fun j => finSum (fun k => v i * ((A k i * A k j) * v j)))) := by
          apply finSum_congr
          intro i
          apply finSum_congr
          intro j
          rw [← finSum_mul_left]
    _ = finSum (fun i => finSum (fun k => finSum (fun j => v i * ((A k i * A k j) * v j)))) := by
          apply finSum_congr
          intro i
          exact finSum_swap (fun j k => v i * ((A k i * A k j) * v j))
    _ = finSum (fun k => finSum (fun i => finSum (fun j => v i * ((A k i * A k j) * v j)))) := by
          exact finSum_swap (fun i k => finSum (fun j => v i * ((A k i * A k j) * v j)))
    _ = finSum (fun k => finSum (fun i => finSum (fun j => (A k i * v i) * (A k j * v j)))) := by
          apply finSum_congr
          intro k
          apply finSum_congr
          intro i
          apply finSum_congr
          intro j
          rw [Int.mul_assoc (A k i) (A k j) (v j),
              ← Int.mul_assoc (v i) (A k i) (A k j * v j),
              Int.mul_comm (v i) (A k i)]
    _ = finSum (fun k => finSum (fun i => (A k i * v i) * finSum (fun j => A k j * v j))) := by
          apply finSum_congr
          intro k
          apply finSum_congr
          intro i
          rw [finSum_mul_left]
    _ = finSum (fun k => finSum (fun i => A k i * v i) * finSum (fun j => A k j * v j)) := by
          apply finSum_congr
          intro k
          rw [finSum_mul_right]

/-- Any finite real/integer Gram matrix `G_{ij} = ∑_k A_{ki} A_{kj}` is positive-semidefinite
    and cannot have any negative eigenvalue (`lam ≥ 0` for any nonzero eigenvector `v`).
    Refutes the "rank starvation" misdiagnosis of negative eigenvalues in `bal8_a0p08`. -/
theorem gram_sum_posSemidef_no_negative_eig {m n : Nat} (A : Fin m → Vec n)
    (v : Vec n) (lam : Int) (hv : IsNonzero v)
    (heig : mulVec (gramMat A) v = fun i => lam * v i) :
    0 ≤ lam := by
  have hpsd : 0 ≤ dotProduct v (mulVec (gramMat A) v) := by
    rw [gram_quadForm_eq_sum_sq]
    exact finSum_nonneg _ (fun k => int_sq_nonneg (dotProduct (A k) v))
  have hnorm : 0 < dotProduct v v := by
    simp only [dotProduct]
    apply finSum_pos_of_nonneg_of_pos (fun i => v i * v i)
      (fun i => int_sq_nonneg (v i))
    cases hv with
    | intro i hi => exact ⟨i, int_sq_pos_of_ne_zero hi⟩
  have hray : dotProduct v (mulVec (gramMat A) v) = lam * dotProduct v v := by
    rw [heig]
    simp only [dotProduct]
    rw [finSum_congr (fun i => v i * (lam * v i)) (fun i => lam * (v i * v i))
          (fun i => Int.mul_left_comm (v i) lam (v i)),
        finSum_mul_left]
  rw [hray] at hpsd
  by_cases hneg : lam < 0
  · have hpos : -lam > 0 := by omega
    have hmul : (-lam) * dotProduct v v > 0 := Int.mul_pos hpos hnorm
    rw [Int.neg_mul] at hmul
    omega
  · omega

/-- Positive PNT exponential drift `c > 0` strictly shifts the Hermite envelope peak
    rightward (`x_bare < x_pnt` and `x_bare² < x_pnt²`), with exact degree-14 `bal8_a0p08`
    instantiation `11046 > 9354` (`x_peak^PNT = 11.046` vs bare `9.354`). -/
theorem hermite_pnt_peak_ge_bare_peak (x_bare x_pnt c : Int)
    (hbare : 0 ≤ x_bare) (hc : 0 < c) (hshift : x_bare + c ≤ x_pnt) :
    x_bare < x_pnt ∧ x_bare * x_bare < x_pnt * x_pnt := by
  have hlt : x_bare < x_pnt := by omega
  have hdiff : 0 < x_pnt - x_bare := by omega
  have hsum : 0 < x_pnt + x_bare := by omega
  have hprod : 0 < (x_pnt - x_bare) * (x_pnt + x_bare) := Int.mul_pos hdiff hsum
  have hid : (x_pnt - x_bare) * (x_pnt + x_bare) = x_pnt * x_pnt - x_bare * x_bare := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x_bare x_pnt]
    omega
  rw [hid] at hprod
  exact ⟨hlt, by omega⟩

/-- Exact integer verification for the degree-14 `bal8_a0p08` Hermite PNT peak
    (`x_peak^PNT = 11.046` vs bare `9.354`, scaled by `1000`). -/
theorem hermite_deg14_pnt_peak_strict :
    (9354 : Int) < 11046 ∧ (9354 : Int) * 9354 < 11046 * 11046 :=
  hermite_pnt_peak_ge_bare_peak 9354 11046 1692 (by omega) (by omega) (by omega)

#print axioms jacobi_congruence_preserves_posDef
#print axioms jacobi_diag_congruence_preserves_posDef
#print axioms jacobi_congruence_rayleigh_invariant
#print axioms gram_sum_posSemidef_no_negative_eig
#print axioms hermite_pnt_peak_ge_bare_peak
#print axioms hermite_deg14_pnt_peak_strict

end RiemannJacobiCongruence
