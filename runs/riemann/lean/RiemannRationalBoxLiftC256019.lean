/-
  runs/riemann/lean/RiemannRationalBoxLiftC256019.lean
  Status: R45_PENDING_CI (zero-duplication modular import, scale 10^20)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^20 * W_{256019, C^1-Leg}^{(4)}`
  (`c = 256019`, `22,673` prime powers, `L ≈ 6.22650347`).
  Imports `RiemannSylvester4x4`, `RiemannIntervalMulBounds`, and `RiemannRationalBoxLift`.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC256019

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
    (107808655916927420357009387421333104273301788587803039987072918490989801553483967247 : Int) - 107635577641736463878513157285031849001160236711862021182952252673543935713055833616 = 173078275190956478496230136301255272141551875941018804120665817445865840428133631 := by
  decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 511056436521 ≤ a) (ha2 : a ≤ 511056436522)
    (hb1 : 598820601635 ≤ b) (hb2 : b ≤ 598820601636)
    (hc1 : 1127821158182 ≤ c) (hc2 : c ≤ 1127821158183)
    (hg1 : 2747718075626 ≤ g) (hg2 : g ≤ 2747718075627)
    (hu1 : 532558269207 ≤ u) (hu2 : u ≤ 532558269208)
    (hv1 : 576399065285 ≤ v) (hv2 : v ≤ 576399065286)
    (hw1 : 624685589296 ≤ w) (hw2 : w ≤ 624685589297)
    (hd1 : 745394033000 ≤ d) (hd2 : d ≤ 745394033001)
    (he1 : 945940727673 ≤ e) (he2 : e ≤ 945940727674)
    (hf1 : 1678126911109 ≤ f) (hf2 : f ≤ 1678126911110)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 306031122786944406311835) (hi := 306031122788054283349992) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 283618310100755484408849) (hi := 283618310101820600947264) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 576380262133479982764822) (hi := 576380262135118860359526) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 332235882461421692131225) (hi := 332235882462574490261796) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 1404239008293763146337146) (hi := 1404239008297021920849294) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 390232085474090789775616) (hi := 390232085475340160954209) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 380938418308996679193000) (hi := 380938418310253129662522) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := 306966088580712198178995) (hi := 306966088581821155513488) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := 483429097444645072545633) (hi := 483429097446102069709828) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := 332681476234032605608272) (hi := 332681476235189849466776) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 857617559221358468211789) (hi := 857617559223547651559420) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := 360068189767223801189360) (hi := 360068189768424885843942) (by decide) (by decide)
  have hS11_lo : 22412812685123805364571 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 22412812687298798941143 := by omega
  have hS22_lo : 244144379670905492503026 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 244144379673697168228301 := by omega
  have hS33_lo : 1014006922818422985382937 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 1014006922822931131073678 := by omega
  have hS12_lo : 73972329727175523679512 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 73972329729540931483527 := by omega
  have hS13_lo : 150747621209455223078857 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 150747621212069464101556 := by omega
  have hS23_lo : 497549369452933582367847 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 497549369456323850370060 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 5471962249689753131741110629185833441250691846) (hi := 5471962250283334894395753250969440880085888043) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 5471905565265975685520546685468517431288558144) (hi := 5471905565615925137561805358618236721072359729) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 22726747222548106135243312692696465719327725027) (hi := 22726747224854604903906553752597212331118533954) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 22724845300309394214195466773407750046440426449) (hi := 22724845301097575445082396400873148982281621136) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 11151480819150060586433765190729695355263348637) (hi := 11151480820308212710714687285027090696709378580) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 11151152741693180068783914918681846761971277784) (hi := 11151152742243141167353040163052554557269068012) (by decide) (by decide)
  have hT11_lo : 56684073827994179305270567596720178332117 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 56685017359208875206565500923448797329899 := by omega
  have hT22_lo : 1901921450530690160916291823316737046103891 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 1901924545210689711086979189462284678107505 := by omega
  have hT12_lo : 328076906919419080725027677140797994280625 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 328078615032641930772366345243934738100796 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 107808655916927420357009387421333104273301788587803039987072918490989801553483967247) (hi := 107810625861173391467580989326993309035086513450200385653356034571825981944472791995) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 107635577641736463878513157285031849001160236711862021182952252673543935713055833616) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^20 * W_{256019, C^1-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c256019_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 511056436521 ≤ a) (ha_hi : a ≤ D * 511056436522)
    (hb_lo : D * 598820601635 ≤ b) (hb_hi : b ≤ D * 598820601636)
    (hc_lo : D * 1127821158182 ≤ c) (hc_hi : c ≤ D * 1127821158183)
    (hg_lo : D * 2747718075626 ≤ g) (hg_hi : g ≤ D * 2747718075627)
    (hu_lo : D * 532558269207 ≤ u) (hu_hi : u ≤ D * 532558269208)
    (hv_lo : D * 576399065285 ≤ v) (hv_hi : v ≤ D * 576399065286)
    (hw_lo : D * 624685589296 ≤ w) (hw_hi : w ≤ D * 624685589297)
    (hd_lo : D * 745394033000 ≤ d) (hd_hi : d ≤ D * 745394033001)
    (he_lo : D * 945940727673 ≤ e) (he_hi : e ≤ D * 945940727674)
    (hf_lo : D * 1678126911109 ≤ f) (hf_hi : f ≤ D * 1678126911110)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      511056436521 511056436522 a
      598820601635 598820601636 b
      1127821158182 1127821158183 c
      2747718075626 2747718075627 g
      532558269207 532558269208 u
      576399065285 576399065286 v
      624685589296 624685589297 w
      745394033000 745394033001 d
      945940727673 945940727674 e
      1678126911109 1678126911110 f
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

#print axioms weil_c256019_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC256019
