/-
  runs/riemann/lean/RiemannRationalBoxLiftC16001.lean
  Status: REFACTORED_R42_PENDING_CI (zero-duplication modular import)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^18 * W_{16001, C^1-Leg}^{(4)}`
  (`c = 16001`, `1,921` prime powers, `L ≈ 4.840176383`).
  Refactored in R42 to import `RiemannSylvester4x4`, `RiemannIntervalMulBounds`, and
  `RiemannRationalBoxLift`, removing ~450 lines of duplicated Schur/box boilerplate.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC16001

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
    (17679427879999839265104482527195531866240707008607971229848593817988606976 : Int) - 17647973004730193109804853539098149291875685984352613617899212088566528576 = 31454875269646155299628988097382574365021024255357611949381729422078400 := by
  decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 57823842964 ≤ a) (ha2 : a ≤ 57823842965)
    (hb1 : 44142820408 ≤ b) (hb2 : b ≤ 44142820409)
    (hc1 : 21018226740 ≤ c) (hc2 : c ≤ 21018226741)
    (hg1 : 21648686557 ≤ g) (hg2 : g ≤ 21648686558)
    (hu1 : 50297702122 ≤ u) (hu2 : u ≤ 50297702123)
    (hv1 : 30790168382 ≤ v) (hv2 : v ≤ 30790168383)
    (hw1 : (-4006874703 : Int) ≤ w) (hw2 : w ≤ (-4006874702 : Int))
    (hd1 : 28128181266 ≤ d) (hd2 : d ≤ 28128181267)
    (he1 : (-593204520 : Int) ≤ e) (he2 : e ≤ (-593204519 : Int))
    (hf1 : 7804997958 ≤ f) (hf2 : f ≤ 7804997959)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 2552507515260246409312) (hi := 2552507515362213072685) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 2529858838753443302884) (hi := 2529858838854038707129) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 1215354642395505657360) (hi := 1215354642474347727065) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 948034468991912497924) (hi := 948034469053492834689) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 1251810251848825834948) (hi := 1251810251928298364470) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 16055044877527588804) (hi := 16055044885541338209) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 1626479536388110712424) (hi := 1626479536474062736655) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := 1548674717564058706604) (hi := 1548674717645146577109) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := (-34301365010608201800 : Int)) (hi := (-34301364952191154316 : Int)) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := (-201536590255678094469 : Int)) (hi := (-201536590201373517644 : Int)) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 451314976257732667512) (hi := 451314976323361508435) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := (-123372346794953115249 : Int)) (hi := (-123372346760156072164 : Int)) (by decide) (by decide)
  have hS11_lo : 22648676406207702183 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 22648676608769769801 := by omega
  have hS22_lo : 267320173342012822671 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 267320173482435229141 := by omega
  have hS33_lo : 1235755206963284496739 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 1235755207050770775666 := by omega
  have hS12_lo : 77804818742964135315 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 77804818910004030051 := by omega
  have hS13_lo : 167235225190765315844 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 167235225303486940153 := by omega
  have hS23_lo : 574687323017888739676 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 574687323118314623684 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 6054448102874598968941214069308758590793) (hi := 6054448160203907669865746277059256970941) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 6053589819625503209417601704365630149225) (hi := 6053589845618520702876506145061311062601) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 27988219799797657543698064230856746681237) (hi := 27988220052096235775012735437809032462466) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 27967620544605986071126215529061077432336) (hi := 27967620582308038534201301693430603663409) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 13015907213781921225766138923737823912708) (hi := 13015907332466286980170141331200622566884) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 13011706383406285158021195201130329430860) (hi := 13011706420111525136641142236076650537803) (by decide) (by decide)
  have hT11_lo : 858257256078266064707924247447528192 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 858340578404460448144572693626821716 := by omega
  have hT22_lo : 20599217489619009496762537426143017828 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 20599507490249703886519908747955030130 := by omega
  have hT12_lo : 4200793670396089124996687661173374905 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 4200949060001822148946130070293136024 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 17679427879999839265104482527195531866240707008607971229848593817988606976) (hi := 17681393174027946229348222034287449900028547974679693658346823566918303080) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 17647973004730193109804853539098149291875685984352613617899212088566528576) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^18 * W_{16001, C^1-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c16001_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 57823842964 ≤ a) (ha_hi : a ≤ D * 57823842965)
    (hb_lo : D * 44142820408 ≤ b) (hb_hi : b ≤ D * 44142820409)
    (hc_lo : D * 21018226740 ≤ c) (hc_hi : c ≤ D * 21018226741)
    (hg_lo : D * 21648686557 ≤ g) (hg_hi : g ≤ D * 21648686558)
    (hu_lo : D * 50297702122 ≤ u) (hu_hi : u ≤ D * 50297702123)
    (hv_lo : D * 30790168382 ≤ v) (hv_hi : v ≤ D * 30790168383)
    (hw_lo : D * (-4006874703 : Int) ≤ w) (hw_hi : w ≤ D * (-4006874702 : Int))
    (hd_lo : D * 28128181266 ≤ d) (hd_hi : d ≤ D * 28128181267)
    (he_lo : D * (-593204520 : Int) ≤ e) (he_hi : e ≤ D * (-593204519 : Int))
    (hf_lo : D * 7804997958 ≤ f) (hf_hi : f ≤ D * 7804997959)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      57823842964 57823842965 a
      44142820408 44142820409 b
      21018226740 21018226741 c
      21648686557 21648686558 g
      50297702122 50297702123 u
      30790168382 30790168383 v
      (-4006874703 : Int) (-4006874702 : Int) w
      28128181266 28128181267 d
      (-593204520 : Int) (-593204519 : Int) e
      7804997958 7804997959 f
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

#print axioms weil_c16001_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC16001
