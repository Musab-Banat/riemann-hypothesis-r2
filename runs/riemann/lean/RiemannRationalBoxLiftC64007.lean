/-
  runs/riemann/lean/RiemannRationalBoxLiftC64007.lean
  Status: NEW_R41_PENDING_CI
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^18 * W_{64007, C^1-Leg}^{(4)}`
  (`c = 64007`, `6,505` prime powers, `L ≈ 5.533373866`, 3 negative off-diagonals `v, w, e < 0`).
  Directly imports `RiemannSylvester4x4`, `RiemannIntervalMulBounds`, and `RiemannRationalBoxLift`
  so all interval Schur products use sign-agnostic 4-corner bounds without manual sign casework.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC64007

open RiemannSylvester4x4 (quad4 sylvester_4x4_pos_def)
open RiemannIntervalMulBounds (intMin intMax int_mul_bounds_box int_sq_bounds_box)
open RiemannRationalBoxLift (quad4_rational_box_ge_corner)

private theorem mul_box_bounds {a_lo a a_hi b_lo b b_hi lo hi : Int}
    (ha1 : a_lo ≤ a) (ha2 : a ≤ a_hi)
    (hb1 : b_lo ≤ b) (hb2 : b ≤ b_hi)
    (hlo : intMin (intMin (a_lo * b_lo) (a_lo * b_hi))
                  (intMin (a_hi * b_lo) (a_hi * b_hi)) = lo)
    (hhi : intMax (intMax (a_lo * b_lo) (a_lo * b_hi))
                  (intMax (a_hi * b_lo) (a_hi * b_hi)) = hi) :
    lo ≤ a * b ∧ a * b ≤ hi := by
  have h := int_mul_bounds_box a_lo a a_hi b_lo b b_hi ha1 ha2 hb1 hb2
  rw [hlo, hhi] at h
  exact h

private theorem sq_box_upper {a_lo a a_hi hi : Int}
    (ha1 : a_lo ≤ a) (ha2 : a ≤ a_hi)
    (hhi : intMax (a_lo * a_lo) (a_hi * a_hi) = hi) :
    a * a ≤ hi := by
  have h := (int_sq_bounds_box a_lo a a_hi ha1 ha2).2
  rw [hhi] at h
  exact h

/-- Certified 2x2 Schur minor lower bound for `10^18 * W_{64007, C^1-Leg}^{(4)}`. -/
theorem weil_c64007_4x4_s11_lower_bound :
    (21888476521355620204 : Int) - 20348938214690467600 = 1539538306665152604 := by
  decide

/-- Certified 4x4 final Schur minor lower bound (`U11_lo > 0`) for `10^18 * W_{64007, C^1-Leg}^{(4)}`. -/
theorem weil_c64007_4x4_u11_lower_bound :
    (28715076620648478131923392703567377945426145091297991415657871470780 : Int) - 28550723170850721379928803866804721131366700518807385004366242088649 = 164353449797756751994588836762656814059444572490606411291629382131 := by
  decide

/-- Certified 4x4 positive-definiteness for all integer matrices in the `c = 64007` box
    (handling `v < 0, w < 0, e < 0` uniformly via `int_mul_bounds_box` and `int_sq_bounds_box`). -/
theorem weil_c64007_4x4_pos_def_certified
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 6610912244 ≤ a) (ha2 : a ≤ 6610912245)
    (hb1 : 3310961591 ≤ b) (hb2 : b ≤ 3310961592)
    (hc1 : 2667147787 ≤ c) (hc2 : c ≤ 2667147788)
    (hg1 : 22609324659 ≤ g) (hg2 : g ≤ 22609324660)
    (hu1 : 4510979739 ≤ u) (hu2 : u ≤ 4510979740)
    (hv1 : (-529915834 : Int) ≤ v) (hv2 : v ≤ (-529915833 : Int))
    (hw1 : (-8573815405 : Int) ≤ w) (hw2 : w ≤ (-8573815404 : Int))
    (hd1 : 420203402 ≤ d) (hd2 : d ≤ 420203403)
    (he1 : (-4214773729 : Int) ≤ e) (he2 : e ≤ (-4214773728 : Int))
    (hf1 : 6178637857 ≤ f) (hf2 : f ≤ 6178637858)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 21888476521355620204) (hi := 21888476531277494040) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 20348938205668508121) (hi := 20348938214690467600) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 17632279961635804028) (hi := 17632279970913864060) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 280810790064083889) (hi := 280810791123915556) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 149468261216754224796) (hi := 149468261245974461700) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 73510310581867683216) (hi := 73510310599015314025) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 2777927815252254088) (hi := 2777927822283369735) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := (-2390439591079203160 : Int)) (hi := (-2390439586038307587 : Int)) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := (-27863499254950411605 : Int)) (hi := (-27863499244124725632 : Int)) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := (-38676307586454894700 : Int)) (hi := (-38676307573370099556 : Int)) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 40846432660083221108) (hi := 40846432672872771210) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := 4543400531798891532) (hi := 4543400540902622770) (by decide) (by decide)
  have hS11_lo : 1539538306665152604 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 1539538325608985919 := by omega
  have hS22_lo : 17351469170511888472 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 17351469180849780171 := by omega
  have hS33_lo : 75957950617738910771 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 75957950664106778484 := by omega
  have hS12_lo : 5168367401290561675 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 5168367413362572895 := by omega
  have hS13_lo : 10812808318419687951 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 10812808342330169068 := by omega
  have hS23_lo : 36303032119180598338 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 36303032141073879678 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 26713251464922472833035511062108381088) (hi := 26713251809541393046179534153384412149) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 26712021594722953779184339436978805625) (hi := 26712021719508132439841600374188681025) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 116940174671789044886562939017454297684) (hi := 116940176182108909758941126109208166796) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 116916823730885999859250490812214578401) (hi := 116916824247964898669590542125463988624) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 55889908595573944820519548758798772152) (hi := 55889909316998079811638073612602254082) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 55884566029323730738994843235019877925) (hi := 55884566283434225521590581528824211860) (by decide) (by decide)
  have hT11_lo : 1229745414340393193910687919700063 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 1230214818439266995194716405606524 := by omega
  have hT22_lo : 23350423824146216972396891990309060 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 23352451222909899690635296993588395 := by omega
  have hT12_lo : 5342312139719298928967229974560292 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 5343287674349072643230377582376157 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 28715076620648478131923392703567377945426145091297991415657871470780) (hi := 28728531541303940757431970352426782505338539735184748197859182688980) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 28550723170850721379928803866804721131366700518807385004366242088649) (by decide)
  have hU11_eq := weil_c64007_4x4_u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^18 * W_{64007, C^1-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c64007_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 6610912244 ≤ a) (ha_hi : a ≤ D * 6610912245)
    (hb_lo : D * 3310961591 ≤ b) (hb_hi : b ≤ D * 3310961592)
    (hc_lo : D * 2667147787 ≤ c) (hc_hi : c ≤ D * 2667147788)
    (hg_lo : D * 22609324659 ≤ g) (hg_hi : g ≤ D * 22609324660)
    (hu_lo : D * 4510979739 ≤ u) (hu_hi : u ≤ D * 4510979740)
    (hv_lo : D * (-529915834 : Int) ≤ v) (hv_hi : v ≤ D * (-529915833 : Int))
    (hw_lo : D * (-8573815405 : Int) ≤ w) (hw_hi : w ≤ D * (-8573815404 : Int))
    (hd_lo : D * 420203402 ≤ d) (hd_hi : d ≤ D * 420203403)
    (he_lo : D * (-4214773729 : Int) ≤ e) (he_hi : e ≤ D * (-4214773728 : Int))
    (hf_lo : D * 6178637857 ≤ f) (hf_hi : f ≤ D * 6178637858)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      6610912244 6610912245 a
      3310961591 3310961592 b
      2667147787 2667147788 c
      22609324659 22609324660 g
      4510979739 4510979740 u
      (-529915834 : Int) (-529915833 : Int) v
      (-8573815405 : Int) (-8573815404 : Int) w
      420203402 420203403 d
      (-4214773729 : Int) (-4214773728 : Int) e
      6178637857 6178637858 f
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
    weil_c64007_4x4_pos_def_certified a' b' c' g' u' v' w' d' e' f' x y z t
      ha1 ha2 hb1 hb2 hc1 hc2 hg1 hg2
      hu1 hu2 hv1 hv2 hw1 hw2 hd1 hd2 he1 he2 hf1 hf2 hne
  have hDpos : D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t > 0 :=
    Int.mul_pos hD hcorner
  change D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t ≤ quad4 a b c g u v w d e f x y z t at hge
  omega

#print axioms weil_c64007_4x4_s11_lower_bound
#print axioms weil_c64007_4x4_u11_lower_bound
#print axioms weil_c64007_4x4_pos_def_certified
#print axioms weil_c64007_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC64007
