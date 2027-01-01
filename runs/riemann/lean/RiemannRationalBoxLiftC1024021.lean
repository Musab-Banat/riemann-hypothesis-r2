/-
  runs/riemann/lean/RiemannRationalBoxLiftC1024021.lean
  Status: R48_PENDING_CI (zero-duplication modular import, scale 10^20)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^20 * W_{1024021, C^1-Leg}^{(4)}`
  (`c = 1024021`, `80,502` prime powers, `L ≈ 6.919623796`).
  Imports `RiemannSylvester4x4`, `RiemannIntervalMulBounds`, and `RiemannRationalBoxLift`.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC1024021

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

private theorem u11_lower_bound :
    (890880756089725420278941332997667769676794628778089473344972325829943881924098464 : Int) - 887274286444758680191457081032045005426234580798542239393372714363424137711788164 = 3606469644966740087484251965622764250560047979547233951599611466519744212310300 := by
  decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 739482481107 ≤ a) (ha2 : a ≤ 739482481108)
    (hb1 : 973859565415 ≤ b) (hb2 : b ≤ 973859565416)
    (hc1 : 1623352205914 ≤ c) (hc2 : c ≤ 1623352205915)
    (hg1 : 2806750652973 ≤ g) (hg2 : g ≤ 2806750652974)
    (hu1 : 847035867450 ≤ u) (hu2 : u ≤ 847035867451)
    (hv1 : 1082784329744 ≤ v) (hv2 : v ≤ 1082784329745)
    (hw1 : 1402385748606 ≤ w) (hw2 : w ≤ 1402385748607)
    (hd1 : 1251991898932 ≤ d) (hd2 : d ≤ 1251991898933)
    (he1 : 1629455224173 ≤ e) (he2 : e ≤ 1629455224174)
    (hf1 : 2128111147958 ≤ f) (hf2 : f ≤ 2128111147959)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 720152087682868968114405) (hi := 720152087684582310160928) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 717469760746773969502500) (hi := 717469760748468041237401) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 1200440516939806278666798) (hi := 1200440516942169113353820) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 1172421904739163323105536) (hi := 1172421904741328891765025) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 2075542936709166385881111) (hi := 2075542936712712619015192) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 1966685787893211030943236) (hi := 1966685787896015802440449) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 925826075748099743477724) (hi := 925826075750091217857764) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := 917157164005975876432800) (hi := 917157164007905696629995) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := 1204953592024212922199511) (hi := 1204953592026581859904792) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := 1187871029070000838274700) (hi := 1187871029072250259890757) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 1573700911763447816629506) (hi := 1573700911766315410258572) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := 1518481312846885392336864) (hi := 1518481312849370562415215) (by decide) (by decide)
  have hS11_lo : 2682326934400926877004 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 2682326937808340658428 := by omega
  have hS22_lo : 28018612198477386901773 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 28018612203005790248284 := by omega
  have hS33_lo : 108857148813150583440662 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 108857148819501588071956 := by omega
  have hS12_lo : 8668911740194046847729 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 8668911744115341424964 := by omega
  have hS13_lo : 17082562951962662308754 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 17082562956581021630092 := by omega
  have hS23_lo : 55219598914077254214291 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 55219598919430017921708 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 75155078164510263363286247588424464200528092) (hi := 75155078272127926986360587316102350157137552) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 75150030759274177592813495056033561712457441) (hi := 75150030827260890802893532398744726042401296) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 291990462263603700073918221935153132806336648) (hi := 291990462651560519951036169707648544081845168) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 291813957007767307381617125466803581625032516) (hi := 291813957165554135086026254278538764879928464) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 148117017474045592077792220278321088416064164) (hi := 148117017676559476706452263457697284874355024) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 148087230526872996821973610846680235021719666) (hi := 148087230633894907650071858496781717382416688) (by decide) (by decide)
  have hT11_lo : 5047337249372560392715189679738158126796 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 5047512853749393547092260068788444680111 := by omega
  have hT22_lo : 176505098049564987891967656614367926408184 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 176505643793212569419044240844962456812652 := by omega
  have hT12_lo : 29786840150684427720361781539371033647476 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 29787149686479884478652611017049852635358 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 890880756089725420278941332997667769676794628778089473344972325829943881924098464) (hi := 890914505805552308787779073400407379512428414692810928063989601387792058797564372) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 887274286444758680191457081032045005426234580798542239393372714363424137711788164) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^20 * W_{1024021, C^1-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c1024021_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 739482481107 ≤ a) (ha_hi : a ≤ D * 739482481108)
    (hb_lo : D * 973859565415 ≤ b) (hb_hi : b ≤ D * 973859565416)
    (hc_lo : D * 1623352205914 ≤ c) (hc_hi : c ≤ D * 1623352205915)
    (hg_lo : D * 2806750652973 ≤ g) (hg_hi : g ≤ D * 2806750652974)
    (hu_lo : D * 847035867450 ≤ u) (hu_hi : u ≤ D * 847035867451)
    (hv_lo : D * 1082784329744 ≤ v) (hv_hi : v ≤ D * 1082784329745)
    (hw_lo : D * 1402385748606 ≤ w) (hw_hi : w ≤ D * 1402385748607)
    (hd_lo : D * 1251991898932 ≤ d) (hd_hi : d ≤ D * 1251991898933)
    (he_lo : D * 1629455224173 ≤ e) (he_hi : e ≤ D * 1629455224174)
    (hf_lo : D * 2128111147958 ≤ f) (hf_hi : f ≤ D * 2128111147959)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      739482481107 739482481108 a
      973859565415 973859565416 b
      1623352205914 1623352205915 c
      2806750652973 2806750652974 g
      847035867450 847035867451 u
      1082784329744 1082784329745 v
      1402385748606 1402385748607 w
      1251991898932 1251991898933 d
      1629455224173 1629455224174 e
      2128111147958 2128111147959 f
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
    pos_def_corners a' b' c' g' u' v' w' d' e' f' x y z t
      ha1 ha2 hb1 hb2 hc1 hc2 hg1 hg2
      hu1 hu2 hv1 hv2 hw1 hw2 hd1 hd2 he1 he2 hf1 hf2 hne
  have hDpos : D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t > 0 :=
    Int.mul_pos hD hcorner
  change D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t ≤ quad4 a b c g u v w d e f x y z t at hge
  omega

#print axioms weil_c1024021_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC1024021
