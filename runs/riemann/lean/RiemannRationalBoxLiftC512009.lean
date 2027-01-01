/-
  runs/riemann/lean/RiemannRationalBoxLiftC512009.lean
  Status: R47_PENDING_CI (zero-duplication modular import, scale 10^20)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^20 * W_{512009, C^1-Leg}^{(4)}`
  (`c = 512009`, `42,632` prime powers, `L ≈ 6.573048741`).
  Imports `RiemannSylvester4x4`, `RiemannIntervalMulBounds`, and `RiemannRationalBoxLift`.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC512009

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
    (12370267455808414727560273112733567913006188664648704522337203115376650821204446809398 : Int) - 12369911566943979866227989759261197525497796702411334501828093540760655954248631977801 = 355888864434861332283353472370387508391962237370020509109574615994866955814831597 := by
  decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 3340828966645 ≤ a) (ha2 : a ≤ 3340828966646)
    (hb1 : 3159016158681 ≤ b) (hb2 : b ≤ 3159016158682)
    (hc1 : 2630010556154 ≤ c) (hc2 : c ≤ 2630010556155)
    (hg1 : 1646982130675 ≤ g) (hg2 : g ≤ 1646982130676)
    (hu1 : 3247807476083 ≤ u) (hu2 : u ≤ 3247807476084)
    (hv1 : 2953640094403 ≤ v) (hv2 : v ≤ 2953640094404)
    (hw1 : 2284218886189 ≤ w) (hw2 : w ≤ 2284218886190)
    (hd1 : 2876929941060 ≤ d) (hd2 : d ≤ 2876929941061)
    (he1 : 2232367794197 ≤ e) (he2 : e ≤ 2232367794198)
    (hf1 : 2059301905173 ≤ f) (hf2 : f ≤ 2059301905174)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 10553732689021102576195245) (hi := 10553732689027602421320572) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 10548253401700626617022889) (hi := 10548253401707122231975056) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 8786415448581409565483330) (hi := 8786415448587380405006130) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 8723989807264962751926409) (hi := 8723989807270870032115216) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 5502285609705740606335375) (hi := 5502285609710728417432696) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 5217655920022515734943721) (hi := 5217655920027084172716100) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 9611330882101540555943700) (hi := 9611330882107758314851406) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := 9592854380260561284663449) (hi := 9592854380266762732233936) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := 7457958991058741537559065) (hi := 7457958991064314734319908) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := 7418703175574617516517687) (hi := 7418703175580149542879960) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 6879775455869193369954585) (hi := 6879775455874593500826404) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := 6746760486640393472900167) (hi := 6746760486645631331880760) (by decide) (by decide)
  have hS11_lo : 5479287313980344220189 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 5479287326975804297683 := by omega
  have hS22_lo : 62425641310539533368114 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 62425641322417653079721 := by omega
  have hS33_lo : 284629689678656433619275 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 284629689688212682488975 := by omega
  have hS12_lo : 18476501834777823709764 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 18476501847197030187957 := by omega
  have hS13_lo : 39255815478591994679105 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 39255815489697217802221 := by omega
  have hS23_lo : 133014969223562038073825 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 133014969234200027926237 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 342048024499926575019226301764301664007653546) (hi := 342048025376260135286412764243104292414586443) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 341381120050548285956571469137823031308935696) (hi := 341381120509475268672443356208124370747833849) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 1559567847838424314786579683171810992794542975) (hi := 1559567851589679517200239456110537722265544925) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 1541019048889262836258157862074468631923601025) (hi := 1541019049761152015920753453465871881472532841) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 728827233436149392163269040902572497237452925) (hi := 728827235223028717399980867567162682714008871) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 725310146715904681451571252403223999835281220) (hi := 725310147408616434897837942022778570082052497) (by decide) (by decide)
  have hT11_lo : 666903990451306346782945556177293259819697 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 666905325711849329841295105281261105650747 := by omega
  have hT22_lo : 18548798077272298865826229705939111322010134 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 18548802700416680942081594036069090341943900 := by omega
  have hT12_lo : 3517086027532957265431098879793927155400428 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 3517088507124035948409615163938682878727651 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 12370267455808414727560273112733567913006188664648704522337203115376650821204446809398) (hi := 12370295306486217010750250916858980887711432445053128928886252534719321494758467093300) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 12369911566943979866227989759261197525497796702411334501828093540760655954248631977801) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^20 * W_{512009, C^1-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c512009_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 3340828966645 ≤ a) (ha_hi : a ≤ D * 3340828966646)
    (hb_lo : D * 3159016158681 ≤ b) (hb_hi : b ≤ D * 3159016158682)
    (hc_lo : D * 2630010556154 ≤ c) (hc_hi : c ≤ D * 2630010556155)
    (hg_lo : D * 1646982130675 ≤ g) (hg_hi : g ≤ D * 1646982130676)
    (hu_lo : D * 3247807476083 ≤ u) (hu_hi : u ≤ D * 3247807476084)
    (hv_lo : D * 2953640094403 ≤ v) (hv_hi : v ≤ D * 2953640094404)
    (hw_lo : D * 2284218886189 ≤ w) (hw_hi : w ≤ D * 2284218886190)
    (hd_lo : D * 2876929941060 ≤ d) (hd_hi : d ≤ D * 2876929941061)
    (he_lo : D * 2232367794197 ≤ e) (he_hi : e ≤ D * 2232367794198)
    (hf_lo : D * 2059301905173 ≤ f) (hf_hi : f ≤ D * 2059301905174)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      3340828966645 3340828966646 a
      3159016158681 3159016158682 b
      2630010556154 2630010556155 c
      1646982130675 1646982130676 g
      3247807476083 3247807476084 u
      2953640094403 2953640094404 v
      2284218886189 2284218886190 w
      2876929941060 2876929941061 d
      2232367794197 2232367794198 e
      2059301905173 2059301905174 f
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

#print axioms weil_c512009_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC512009
