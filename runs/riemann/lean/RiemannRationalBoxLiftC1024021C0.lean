/-
  runs/riemann/lean/RiemannRationalBoxLiftC1024021C0.lean
  Status: R52_PENDING_CI (first C^0-Legendre zero-duplication modular import, scale 10^18)
  Proof Gate: لم أثبت المسألة (Does NOT prove the Riemann Hypothesis).
  Axiom Hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`, 0 `_native.`.
  Standard axioms only: {propext, Classical.choice, Quot.sound}.

  Zero-duplication full rational-box positivity certificate for `10^18 * W_{1024021, C^0-Leg}^{(4)}`
  (`c = 1024021`, `80,502` prime powers, `L ≈ 6.919623796`, basis `(1 - u^2) P_{2k}(u)`).
  Imports `RiemannSylvester4x4`, `RiemannIntervalMulBounds`, and `RiemannRationalBoxLift`.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC1024021C0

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
    (967296688225274152843952699092161794139774803757787165519326289379660375223532588809027016 : Int) - 967269219557254732809768647246177984189745586278969362831770901631302903435842497568601601 = 27468668019420034184051845983809950029217478817802687555387748357471787690091240425415 := by
  decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha1 : 18118494707541 ≤ a) (ha2 : a ≤ 18118494707542)
    (hb1 : 17167212786284 ≤ b) (hb2 : b ≤ 17167212786285)
    (hc1 : 14786150295222 ≤ c) (hc2 : c ≤ 14786150295223)
    (hg1 : 10848471756956 ≤ g) (hg2 : g ≤ 10848471756957)
    (hu1 : 17634534569000 ≤ u) (hu2 : u ≤ 17634534569001)
    (hv1 : 16343382665050 ≤ v) (hv2 : v ≤ 16343382665051)
    (hw1 : 13880667812157 ≤ w) (hw2 : w ≤ 13880667812158)
    (hd1 : 15919589173244 ≤ d) (hd2 : d ≤ 15919589173245)
    (he1 : 13537832784675 ≤ e) (he2 : e ≤ 13537832784676)
    (hf1 : 12617514987284 ≤ f) (hf2 : f ≤ 12617514987285)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab1, hab2⟩ := mul_box_bounds ha1 ha2 hb1 hb2 (lo := 311044054011516838316167644) (hi := 311044054011552124023661470) (by decide) (by decide)
  have ⟨huu1, huu2⟩ := mul_box_bounds hu1 hu2 hu1 hu2 (lo := 310976809465256015761000000) (hi := 310976809465291284830138001) (by decide) (by decide)
  have ⟨hac1, hac2⟩ := mul_box_bounds ha1 ha2 hc1 hc2 (lo := 267902785868885601699669102) (hi := 267902785868918506344671866) (by decide) (by decide)
  have ⟨hvv1, hvv2⟩ := mul_box_bounds hv1 hv2 hv1 hv2 (lo := 267106156936256840491502500) (hi := 267106156936289527256832601) (by decide) (by decide)
  have ⟨hag1, hag2⟩ := mul_box_bounds ha1 ha2 hg1 hg2 (lo := 196557978113315299652405196) (hi := 196557978113344266618869694) (by decide) (by decide)
  have ⟨hww1, hww2⟩ := mul_box_bounds hw1 hw2 hw1 hw2 (lo := 192672938911451397036992649) (hi := 192672938911479158372616964) (by decide) (by decide)
  have ⟨had1, had2⟩ := mul_box_bounds ha1 ha2 hd1 hd2 (lo := 288438992181648417762233004) (hi := 288438992181682455846113790) (by decide) (by decide)
  have ⟨huv1, huv2⟩ := mul_box_bounds hu1 hu2 hv1 hv2 (lo := 288207946581219573113450000) (hi := 288207946581253551030684051) (by decide) (by decide)
  have ⟨hae1, hae2⟩ := mul_box_bounds ha1 ha2 he1 he2 (lo := 245285151660709025751734175) (hi := 245285151660740682079226392) (by decide) (by decide)
  have ⟨huw1, huw2⟩ := mul_box_bounds hu1 hu2 hw1 hw2 (lo := 244779116374288214955333000) (hi := 244779116374319730157714158) (by decide) (by decide)
  have ⟨haf1, haf2⟩ := mul_box_bounds ha1 ha2 hf1 hf2 (lo := 228610378519424401913908644) (hi := 228610378519455137923603470) (by decide) (by decide)
  have ⟨hvw1, hvw2⟩ := mul_box_bounds hv1 hv2 hw1 hw2 (lo := 226857065700524223449012850) (hi := 226857065700554447499490058) (by decide) (by decide)
  have hS11_lo : 67244546225553486029643 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 67244546296108262661470 := by omega
  have hS22_lo : 796628932596074442836501 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 796628932661665853169366 := by omega
  have hS33_lo : 3885039201836141279788232 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 3885039201892869581877045 := by omega
  have hS12_lo : 231045600394866731548953 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 231045600462882732663790 := by omega
  have hS13_lo : 506035286389295594020017 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 506035286452467123893392 := by omega
  have hS23_lo : 1753312818869954414418586 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 1753312818930914474590620 := by omega
  have ⟨hS11S22_1, hS11S22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 53568951082570060109861553919771963301488399143) (hi := 53568951143186701136383727672276269797832528020) (by decide) (by decide)
  have ⟨hS12sq_1, hS12sq_2⟩   := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 53382069461824441977453286197752914466635396209) (hi := 53382069493254037610150341846297681789177164100) (by decide) (by decide)
  have ⟨hS11S33_1, hS11S33_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 261247698195957822087182120487437805333514561176) (hi := 261247698473880564114733321804924934969998956150) (by decide) (by decide)
  have ⟨hS13sq_1, hS13sq_2⟩   := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 256071711071096410668469444163121895810596680289) (hi := 256071711135030457094706606664582145700581265664) (by decide) (by decide)
  have ⟨hS11S23_1, hS11S23_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 117900724896356136034851920254918794197406144798) (hi := 117900725024159961924392391238423647209897411400) (by decide) (by decide)
  have ⟨hS12S13_1, hS12S13_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 116917226564803133682690772947850245578497392201) (hi := 116917226613817134337644823917438917876138675680) (by decide) (by decide)
  have hT11_lo : 186881589316022499711212073474281512311235043 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 186881681362259158930441474523355331197131811 := by omega
  have hT22_lo : 5175987060927364992475513822855659632933295512 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 5175987402784153446263877641803039159402275861 := by omega
  have hT12_lo : 983498282539001697207096337479876321267469118 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 983498459356828241701618290573401631400019199 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 967296688225274152843952699092161794139774803757787165519326289379660375223532588809027016) (hi := 967297228542175519366884257625618427192743660698611358376777928549441374183853309000514271) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 967269219557254732809768647246177984189745586278969362831770901631302903435842497568601601) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by
    omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

/-- Full cleared-denominator rational-box positivity theorem for `10^18 * W_{1024021, C^0-Leg}^{(4)}`:
    extends to all nonzero `v ∈ Q^4` via `RiemannRationalBoxLift.quad4_scale_vec` and `quad4_pos_of_scaled_vec`. -/
theorem weil_c1024021_c0_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 18118494707541 ≤ a) (ha_hi : a ≤ D * 18118494707542)
    (hb_lo : D * 17167212786284 ≤ b) (hb_hi : b ≤ D * 17167212786285)
    (hc_lo : D * 14786150295222 ≤ c) (hc_hi : c ≤ D * 14786150295223)
    (hg_lo : D * 10848471756956 ≤ g) (hg_hi : g ≤ D * 10848471756957)
    (hu_lo : D * 17634534569000 ≤ u) (hu_hi : u ≤ D * 17634534569001)
    (hv_lo : D * 16343382665050 ≤ v) (hv_hi : v ≤ D * 16343382665051)
    (hw_lo : D * 13880667812157 ≤ w) (hw_hi : w ≤ D * 13880667812158)
    (hd_lo : D * 15919589173244 ≤ d) (hd_hi : d ≤ D * 15919589173245)
    (he_lo : D * 13537832784675 ≤ e) (he_hi : e ≤ D * 13537832784676)
    (hf_lo : D * 12617514987284 ≤ f) (hf_hi : f ≤ D * 12617514987285)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hg1, hg2⟩,
    ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      18118494707541 18118494707542 a
      17167212786284 17167212786285 b
      14786150295222 14786150295223 c
      10848471756956 10848471756957 g
      17634534569000 17634534569001 u
      16343382665050 16343382665051 v
      13880667812157 13880667812158 w
      15919589173244 15919589173245 d
      13537832784675 13537832784676 e
      12617514987284 12617514987285 f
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

#print axioms weil_c1024021_c0_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC1024021C0
