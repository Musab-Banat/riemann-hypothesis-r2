/-
  runs/riemann/lean/RiemannRationalBoxLiftC128021.lean
  Status: R43_PENDING_CI (zero-duplication modular import, scale 10^20)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^20 * W_{128021, C^1-Leg}^{(4)}`
  (`c = 128021`, `12,103` prime powers, `L ≈ 5.879974796`).
  Uses scale `10^20` to overcome the `10^18` interval-Schur wrapping barrier discovered in R42
  at `kappa_2(N=4) ≈ 7.64e10`, importing `RiemannSylvester4x4`, `RiemannIntervalMulBounds`,
  and `RiemannRationalBoxLift`.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC128021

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
    (813349648837316232470268398994616509113372673459365976058897443989282369733305138524792 : Int) - 813339786868351524975671275386273900668325065167738583938008267931004108279113664533201 = 9861968964707494597123608342608445047608291627392120889176058278261454191473991591 := by
  decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 5818908515094 ≤ a) (ha2 : a ≤ 5818908515095)
    (hb1 : 5914912775959 ≤ b) (hb2 : b ≤ 5914912775960)
    (hc1 : 5808229142838 ≤ c) (hc2 : c ≤ 5808229142839)
    (hg1 : 4775175172981 ≤ g) (hg2 : g ≤ 4775175172982)
    (hu1 : 5866206998012 ≤ u) (hu2 : u ≤ 5866206998013)
    (hv1 : 5807721922710 ≤ v) (hv2 : v ≤ 5807721922711)
    (hw1 : 5240434194720 ≤ w) (hw2 : w ≤ 5240434194721)
    (hd1 : 5858361881956 ≤ d) (hd2 : d ≤ 5858361881957)
    (he1 : 5290274414416 ≤ e) (he2 : e ≤ 5290274414417)
    (hf1 : 5255491819939 ≤ f) (hf2 : f ≤ 5255491819940)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 34418336318066114191825146) (hi := 34418336318077848013116200) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 34412384543524960971952144) (hi := 34412384543536693385948169) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 33797554016877163004996772) (hi := 33797554016888790142654705) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 33729633931526339213744100) (hi := 33729633931537954657589521) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 27786307475124605299475214) (hi := 27786307475135199383163290) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 27462150549190654875878400) (hi := 27462150549201135744267841) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 34089271839415879272243864) (hi := 34089271839427556542640915) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := 34069298985509109787652520) (hi := 34069298985520783716573243) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := 30783622837229186947195104) (hi := 30783622837240296130124615) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := 30741471745687843860896640) (hi := 30741471745698950502089373) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 30581226102049910111659266) (hi := 30581226102060984511994300) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := 30434984557194468930091200) (hi := 30434984557205517086208631) (by decide) (by decide)
  have hS11_lo : 5951774529420805876977 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 5951774552887041164056 := by omega
  have hS22_lo : 67920085339208347407251 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 67920085362450928910605 := by omega
  have hS33_lo : 324156925923469555207373 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 324156925944544507284890 := by omega
  have hS12_lo : 19972853895095555670621 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 19972853918446754988395 := by omega
  have hS13_lo : 42151091530236445105731 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 42151091552452269227975 := by omega
  have hS23_lo : 146241544844393025450635 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 146241544866515581903100 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 404245033957987738198177940863406141223760227) (hi := 404245035690151046621591280578001563163213880) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 398914892714833709921313084723777829042525641) (hi := 398914893647613894964901830582875816584676025) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 1929308935246653041481595966167915712361351421) (hi := 1929308942978829098616250263163969797619913840) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 1776714517190370579487031723404884143769044361) (hi := 1776714519063213051973257716588973102522600625) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 870396701748008978871054219951931741796530395) (hi := 870396705311415947474084042819188031794973600) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 841877592652212268719531986783018178955428951) (hi := 841877594080204218375303710028785386734350125) (by decide) (by decide)
  have hT11_lo : 5330140310373843233276110280530324639084202 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 5330142975317336700278195854223734120688239 := by omega
  have hT22_lo : 152594416183439989508338249578942609838750796 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 152594425788458519129218539759085653850869479 := by omega
  have hT12_lo : 28519107667804760495750509923146355062180270 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 28519112659203678754552056036169852839544649 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 813349648837316232470268398994616509113372673459365976058897443989282369733305138524792) (hi := 813350106688934823376062778116002096030896483509150804356428602707142311439592039357481) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 813339786868351524975671275386273900668325065167738583938008267931004108279113664533201) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^20 * W_{128021, C^1-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c128021_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 5818908515094 ≤ a) (ha_hi : a ≤ D * 5818908515095)
    (hb_lo : D * 5914912775959 ≤ b) (hb_hi : b ≤ D * 5914912775960)
    (hc_lo : D * 5808229142838 ≤ c) (hc_hi : c ≤ D * 5808229142839)
    (hg_lo : D * 4775175172981 ≤ g) (hg_hi : g ≤ D * 4775175172982)
    (hu_lo : D * 5866206998012 ≤ u) (hu_hi : u ≤ D * 5866206998013)
    (hv_lo : D * 5807721922710 ≤ v) (hv_hi : v ≤ D * 5807721922711)
    (hw_lo : D * 5240434194720 ≤ w) (hw_hi : w ≤ D * 5240434194721)
    (hd_lo : D * 5858361881956 ≤ d) (hd_hi : d ≤ D * 5858361881957)
    (he_lo : D * 5290274414416 ≤ e) (he_hi : e ≤ D * 5290274414417)
    (hf_lo : D * 5255491819939 ≤ f) (hf_hi : f ≤ D * 5255491819940)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      5818908515094 5818908515095 a
      5914912775959 5914912775960 b
      5808229142838 5808229142839 c
      4775175172981 4775175172982 g
      5866206998012 5866206998013 u
      5807721922710 5807721922711 v
      5240434194720 5240434194721 w
      5858361881956 5858361881957 d
      5290274414416 5290274414417 e
      5255491819939 5255491819940 f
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

#print axioms weil_c128021_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC128021
