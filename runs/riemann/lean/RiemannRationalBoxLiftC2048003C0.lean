/-
  runs/riemann/lean/RiemannRationalBoxLiftC2048003C0.lean
  Status: R53_PENDING_CI (two-million octave C^0-Legendre zero-duplication modular import, scale 10^18)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^18 * W_{2048003, C^0-Leg}^{(4)}`
  (`c = 2048003`, `152,557` prime powers, `L ≈ 7.266187865`, basis `(1 - u^2) P_{2k}(u)`).
  Imports `RiemannSylvester4x4`, `RiemannIntervalMulBounds`, and `RiemannRationalBoxLift`.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC2048003C0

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
    (15363661830793947772130700823338663067498831587312979917038701315409768431878047642809920 : Int) - 15359826128880397735253901114843282008926792087777950896445854127344708268733378626457600 = 3835701913550036876799708495381058572039499535029020592847188065060163144669016352320 := by
  decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 8036667894196 ≤ a) (ha2 : a ≤ 8036667894197)
    (hb1 : 9001226537448 ≤ b) (hb2 : b ≤ 9001226537449)
    (hc1 : 11400546240944 ≤ c) (hc2 : c ≤ 11400546240945)
    (hg1 : 15367410524231 ≤ g) (hg2 : g ≤ 15367410524232)
    (hu1 : 8499555087167 ≤ u) (hu2 : u ≤ 8499555087168)
    (hv1 : 9518269340659 ≤ v) (hv2 : v ≤ 9518269340660)
    (hw1 : 10927478781059 ≤ w) (hw2 : w ≤ 10927478781060)
    (hd1 : 10105809026556 ≤ d) (hd2 : d ≤ 10105809026557)
    (he1 : 11635374897326 ≤ e) (he2 : e ≤ 11635374897327)
    (hf1 : 13196777695684 ≤ f) (hf2 : f ≤ 13196777695685)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 72339868321893370695851808) (hi := 72339868321910408590283453) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 72242436679786428968085889) (hi := 72242436679803428078260224) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 91622403950891540115161024) (hi := 91622403950910977329296165) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 90597451241329114590554281) (hi := 90597451241348151129235600) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 123502774777016999202263276) (hi := 123502774777040403280681704) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 119409792510494688457161481) (hi := 119409792510516543414723600) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 81217030948598737162268976) (hi := 81217030948616879639189729) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := 80901054595423890362223053) (hi := 80901054595441908186650880) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := 93509643874273944131319896) (hi := 93509643874293616174111419) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := 92878707863459471653569853) (hi := 92878707863478898687438080) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 106058119613745473597850064) (hi := 106058119613766707043439945) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := 104010686252455660947777881) (hi := 104010686252476106695899600) (by decide) (by decide)
  have hS11_lo : 97431642089942617591584 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 97431642123979622197564 := by omega
  have hS22_lo : 1024952709543388985925424 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 1024952709581862738741884 := by omega
  have hS33_lo : 4092982266500455787539676 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 4092982266545714823520223 := by omega
  have hS12_lo : 315976353156828975618096 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 315976353192989276966676 := by omega
  have hS13_lo : 630936010795045443881816 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 630936010834144520541566 := by omega
  have hS23_lo : 2047433361269366901950464 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 2047433361311046095662064 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 99862825555348388747347854031833031244314031616) (hi := 99862825593983269758567649814462664004649570576) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 99841055754289104545659117361197349645242665216) (hi := 99841055777140704845319231049376379667614488976) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 398785983270154539933379019197512087387963686784) (hi := 398785983413877058386982465143837560289655336772) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 398080249717965700895041055025553834506575457856) (hi := 398080249767303731803514463532839022529933732356) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 199484794458205137414388828869672285847751294976) (hi := 199484794531954508448076016587902045303188012096) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 199360859766336138080597319267827633100174942336) (hi := 199360859801505358018778015896589438785254854616) (by decide) (by decide)
  have hT11_lo : 21769778207683902028622982456651576699542640 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 21769839694165212908532453265314359406905360 := by omega
  have hT22_lo : 705733502850808129864555664673064858029954428 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 705733695911357491941410118283725783079878916 := by omega
  have hT12_lo : 123934656699779395610812973082847062496440360 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 123934765618370367478697320074412203013069760 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 15363661830793947772130700823338663067498831587312979917038701315409768431878047642809920) (hi := 15363709426760992150041268407647889111212096938882559776055947853954090301554883071389760) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 15359826128880397735253901114843282008926792087777950896445854127344708268733378626457600) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^18 * W_{2048003, C^0-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c2048003_c0_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 8036667894196 ≤ a) (ha_hi : a ≤ D * 8036667894197)
    (hb_lo : D * 9001226537448 ≤ b) (hb_hi : b ≤ D * 9001226537449)
    (hc_lo : D * 11400546240944 ≤ c) (hc_hi : c ≤ D * 11400546240945)
    (hg_lo : D * 15367410524231 ≤ g) (hg_hi : g ≤ D * 15367410524232)
    (hu_lo : D * 8499555087167 ≤ u) (hu_hi : u ≤ D * 8499555087168)
    (hv_lo : D * 9518269340659 ≤ v) (hv_hi : v ≤ D * 9518269340660)
    (hw_lo : D * 10927478781059 ≤ w) (hw_hi : w ≤ D * 10927478781060)
    (hd_lo : D * 10105809026556 ≤ d) (hd_hi : d ≤ D * 10105809026557)
    (he_lo : D * 11635374897326 ≤ e) (he_hi : e ≤ D * 11635374897327)
    (hf_lo : D * 13196777695684 ≤ f) (hf_hi : f ≤ D * 13196777695685)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      8036667894196 8036667894197 a
      9001226537448 9001226537449 b
      11400546240944 11400546240945 c
      15367410524231 15367410524232 g
      8499555087167 8499555087168 u
      9518269340659 9518269340660 v
      10927478781059 10927478781060 w
      10105809026556 10105809026557 d
      11635374897326 11635374897327 e
      13196777695684 13196777695685 f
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

#print axioms weil_c2048003_c0_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC2048003C0
