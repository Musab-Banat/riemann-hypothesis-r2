/-
  runs/riemann/lean/RiemannRationalBoxLiftC32003.lean
  Status: REFACTORED_R42_PENDING_CI (zero-duplication modular import)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^18 * W_{32003, C^1-Leg}^{(4)}`
  (`c = 32003`, `3,507` prime powers, `L ≈ 5.186791645`).
  Refactored in R42 to import `RiemannSylvester4x4`, `RiemannIntervalMulBounds`, and
  `RiemannRationalBoxLift`, removing ~450 lines of duplicated Schur/box boilerplate.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC32003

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
    (34428198764782525278817024778566241961630006146501292005162147396228287000 : Int) - 34427745799028057421274980191747181229506103241324583176525887628557740100 = 452965754467857542044586819060732123902905176708828636259767670546900 := by
  decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 78493516375 ≤ a) (ha2 : a ≤ 78493516376)
    (hb1 : 86452486465 ≤ b) (hb2 : b ≤ 86452486466)
    (hc1 : 100147072719 ≤ c) (hc2 : c ≤ 100147072720)
    (hg1 : 103315617200 ≤ g) (hg2 : g ≤ 103315617201)
    (hu1 : 82340658194 ≤ u) (hu2 : u ≤ 82340658195)
    (hv1 : 88328736655 ≤ v) (hv2 : v ≤ 88328736656)
    (hw1 : 88881679959 ≤ w) (hw2 : w ≤ 88881679960)
    (hd1 : 92896634939 ≤ d) (hd2 : d ≤ 92896634940)
    (he1 : 93683037182 ≤ e) (he2 : e ≤ 93683037183)
    (hf1 : 101426593941 ≤ f) (hf2 : f ≤ 101426593942)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 6785959661999943364375) (hi := 6785959662164889367216) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 6779983991821139341636) (hi := 6779983991985820658025) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 7860895892377142273625) (hi := 7860895892555782862720) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 7801965719068340589025) (hi := 7801965719244998062336) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 8109606090481431650000) (hi := 8109606090663240783576) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 7899953032334102241681) (hi := 7899953032511865601600) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 7291783535766793626125) (hi := 7291783535938183777440) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := 7273046313617193901070) (hi := 7273046313787863295920) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := 7353511013105050855250) (hi := 7353511013277227408808) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := 7318576029212518934046) (hi := 7318576029383741272200) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 7961330012368359283875) (hi := 7961330012548279394192) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := 7850806502552502197145) (hi := 7850806502729712613760) (by decide) (by decide)
  have hS11_lo : 5975670014122706350 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 5975670343750025580 := by omega
  have hS22_lo : 58930173132144211289 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 58930173487442273695 := by omega
  have hS33_lo : 209653057969566048400 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 209653058329138541895 := by omega
  have hS12_lo : 18737221978930330205 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 18737222320989876370 := by omega
  have hS13_lo : 34934983721309583050 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 34934984064708474762 := by omega
  have hS23_lo : 110523509638646670115 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 110523509995777197047 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 352147268512813729373271071886901985150) (hi := 352147290060952815393120041429611118100) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 351083487487709839612712005270335342025) (hi := 351083500306201249628989012027884376900) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 1252817491877865321526136538483087340000) (hi := 1252817563133927474212300485770151674100) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 1220453087608165563465190899764847302500) (hi := 1220453111601435065136934322024390956644) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 660452022403262818604103583439465730250) (hi := 660452060968925311317643666886950462260) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 654584544816495217033593880167371025250) (hi := 654584563200681272815684557945645173940) (by decide) (by decide)
  have hT11_lo : 1063768206612479744282059859017608250 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 1063802573242975780408036159275776075 := by omega
  have hT22_lo : 32364380276430256389202216458696383356 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 32364475525761910747109586005304371600 := by omega
  have hT12_lo : 5867459202581545788419025493820556310 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 5867516152430094284049786719579437010 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 34428198764782525278817024778566241961630006146501292005162147396228287000) (hi := 34429412345964832136540316553983660201023637582942596636990453180189470000) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 34427745799028057421274980191747181229506103241324583176525887628557740100) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^18 * W_{32003, C^1-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c32003_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 78493516375 ≤ a) (ha_hi : a ≤ D * 78493516376)
    (hb_lo : D * 86452486465 ≤ b) (hb_hi : b ≤ D * 86452486466)
    (hc_lo : D * 100147072719 ≤ c) (hc_hi : c ≤ D * 100147072720)
    (hg_lo : D * 103315617200 ≤ g) (hg_hi : g ≤ D * 103315617201)
    (hu_lo : D * 82340658194 ≤ u) (hu_hi : u ≤ D * 82340658195)
    (hv_lo : D * 88328736655 ≤ v) (hv_hi : v ≤ D * 88328736656)
    (hw_lo : D * 88881679959 ≤ w) (hw_hi : w ≤ D * 88881679960)
    (hd_lo : D * 92896634939 ≤ d) (hd_hi : d ≤ D * 92896634940)
    (he_lo : D * 93683037182 ≤ e) (he_hi : e ≤ D * 93683037183)
    (hf_lo : D * 101426593941 ≤ f) (hf_hi : f ≤ D * 101426593942)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      78493516375 78493516376 a
      86452486465 86452486466 b
      100147072719 100147072720 c
      103315617200 103315617201 g
      82340658194 82340658195 u
      88328736655 88328736656 v
      88881679959 88881679960 w
      92896634939 92896634940 d
      93683037182 93683037183 e
      101426593941 101426593942 f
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

#print axioms weil_c32003_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC32003
