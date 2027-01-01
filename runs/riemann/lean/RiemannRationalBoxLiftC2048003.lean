/-
R55 Modular Rational-Box Lift Certificate for W_{2048003, C^1-Leg}^{(4)} > 0
Two-Million Octave: c = 2048003 (152,557 prime powers, L = 0.5*ln(2048003) = 7.266187865)
Basis: C^1-Legendre phi_k(x) = (1 - (x/L)^2)^2 P_{2k}(x/L), integer scale 10^20
(Scale 10^18 fails Schur interval wrapping; scale 10^20 yields U11_lo > 0 with
3.50x better kappa_2 and 1.23x wider Schur cancellation margin than C^0 at c=2048003, N=4.)

Zero duplicated Schur algebra: imports RiemannSylvester4x4, RiemannIntervalMulBounds,
and RiemannRationalBoxLift.
Proof Gate: finite-dimensional positivity NEVER proves the Riemann Hypothesis.
-/

import RiemannSylvester4x4
import RiemannIntervalMulBounds
import RiemannRationalBoxLift

namespace RiemannRationalBoxLiftC2048003

open RiemannSylvester4x4 (quad4 sylvester_4x4_pos_def)
open RiemannIntervalMulBounds (intMin intMax int_mul_bounds_box int_sq_bounds_box)
open RiemannRationalBoxLift (quad4_rational_box_ge_corner)

private theorem mul_box_bounds {a_lo a a_hi b_lo b b_hi lo hi : Int}
    (ha0 : a_lo ≤ a) (ha1 : a ≤ a_hi)
    (hb0 : b_lo ≤ b) (hb1 : b ≤ b_hi)
    (hlo : intMin (intMin (a_lo * b_lo) (a_lo * b_hi))
                  (intMin (a_hi * b_lo) (a_hi * b_hi)) = lo)
    (hhi : intMax (intMax (a_lo * b_lo) (a_lo * b_hi))
                  (intMax (a_hi * b_lo) (a_hi * b_hi)) = hi) :
    lo ≤ a * b ∧ a * b ≤ hi := by
  have h := int_mul_bounds_box a_lo a a_hi b_lo b b_hi ha0 ha1 hb0 hb1
  rw [hlo, hhi] at h
  exact h

private theorem sq_box_upper {a_lo a a_hi hi : Int}
    (ha0 : a_lo ≤ a) (ha1 : a ≤ a_hi)
    (hhi : intMax (a_lo * a_lo) (a_hi * a_hi) = hi) :
    a * a ≤ hi := by
  have h := (int_sq_bounds_box a_lo a a_hi ha0 ha1).2
  rw [hhi] at h
  exact h

private theorem u11_lower_bound :
    (2991914387719696547595958124039301900094264437622001776184168924656989866393418900 : Int) - 2990988681919688309174605025965203696521740329556480613708850841326864855630343696 = 925705800008238421353098074098203572524108065521162475318083330125010763075204 := by decide

private theorem pos_def_corners
    (a b c g u v w d e f x y z t : Int)
    (ha0 : 1723744769332 ≤ a) (ha1 : a ≤ 1723744769333)
    (hb0 : 1519156978646 ≤ b) (hb1 : b ≤ 1519156978647)
    (hc0 : 1049542329669 ≤ c) (hc1 : c ≤ 1049542329670)
    (hg0 : 430551326311 ≤ g) (hg1 : g ≤ 430551326312)
    (hu0 : 1617953574481 ≤ u) (hu1 : u ≤ 1617953574482)
    (hv0 : 1341052744253 ≤ v) (hv1 : v ≤ 1341052744254)
    (hw0 : 829217931024 ≤ w) (hw1 : w ≤ 829217931025)
    (hd0 : 1260514195582 ≤ d) (hd1 : d ≤ 1260514195583)
    (he0 : 782300326748 ≤ e) (he1 : e ≤ 782300326749)
    (hf0 : 659139147069 ≤ f) (hf1 : f ≤ 659139147070)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  have ⟨hab_1, hab_2⟩ := mul_box_bounds ha0 ha1 hb0 hb1 (lo := 2618638895735247319684472) (hi := 2618638895738490221432451) (by decide) (by decide)
  have ⟨hu2_1, hu2_2⟩ := mul_box_bounds hu0 hu1 hu0 hu1 (lo := 2617773769175844814419361) (hi := 2617773769179080721568324) (by decide) (by decide)
  have ⟨hac_1, hac_2⟩ := mul_box_bounds ha0 ha1 hc0 hc1 (lo := 1809143100959460304911108) (hi := 1809143100962233592010110) (by decide) (by decide)
  have ⟨hv2_1, hv2_2⟩ := mul_box_bounds hv0 hv1 hv0 hv1 (lo := 1798422462868502224528009) (hi := 1798422462871184330016516) (by decide) (by decide)
  have ⟨hag_1, hag_2⟩ := mul_box_bounds ha0 ha1 hg0 hg1 (lo := 742160596657541357494252) (hi := 742160596659695653589896) (by decide) (by decide)
  have ⟨hw2_1, hw2_2⟩ := mul_box_bounds hw0 hw1 hw0 hw1 (lo := 687602377131723221688576) (hi := 687602377133381657550625) (by decide) (by decide)
  have ⟨had_1, had_2⟩ := mul_box_bounds ha0 ha1 hd0 hd1 (lo := 2172804751303206123491224) (hi := 2172804751306190382456139) (by decide) (by decide)
  have ⟨huv_1, huv_2⟩ := mul_box_bounds hu0 hu1 hv0 hv1 (lo := 2169761081131695680207693) (hi := 2169761081134654686526428) (by decide) (by decide)
  have ⟨hae_1, hae_2⟩ := mul_box_bounds ha0 ha1 he0 he1 (lo := 1348486096278579489692336) (hi := 1348486096281085534788417) (by decide) (by decide)
  have ⟨huw_1, huw_2⟩ := mul_box_bounds hu0 hu1 hw0 hw1 (lo := 1341636115524020104598544) (hi := 1341636115526467276104050) (by decide) (by decide)
  have ⟨haf_1, haf_2⟩ := mul_box_bounds ha0 ha1 hf0 hf1 (lo := 1136187657022144628887908) (hi := 1136187657024527512804310) (by decide) (by decide)
  have ⟨hvw_1, hvw_2⟩ := mul_box_bounds hv0 hv1 hw0 hw1 (lo := 1112024981983530066405072) (hi := 1112024981985700337080350) (by decide) (by decide)
  have hS11_lo : 865126556166598116148 ≤ a * b - u * u := by omega
  have hS11_hi : a * b - u * u ≤ 865126562645407013090 := by omega
  have hS22_lo : 10720638088275974894592 ≤ a * c - v * v := by omega
  have hS22_hi : a * c - v * v ≤ 10720638093731367482101 := by omega
  have hS33_lo : 54558219524159699943627 ≤ a * g - w * w := by omega
  have hS33_hi : a * g - w * w ≤ 54558219527972431901320 := by omega
  have hS12_lo : 3043670168551436964796 ≤ a * d - u * v := by omega
  have hS12_hi : a * d - u * v ≤ 3043670174494702248446 := by omega
  have hS13_lo : 6849980752112213588286 ≤ a * e - u * w := by omega
  have hS13_hi : a * e - u * w ≤ 6849980757065430189873 := by omega
  have hS23_lo : 24162675036444291807558 ≤ a * f - v * w := by omega
  have hS23_hi : a * f - v * w ≤ 24162675040997446399238 := by omega
  have ⟨hp11_1, hp11_2⟩ := mul_box_bounds hS11_lo hS11_hi hS22_lo hS22_hi (lo := 9274708709218656247512113527719170073071616) (hi := 9274708783395226711842668006225960447702090) (by decide) (by decide)
  have ⟨hs12sq_1, hs12sq_2⟩ := mul_box_bounds hS12_lo hS12_hi hS12_lo hS12_hi (lo := 9263928094929932702868185537599424943321616) (hi := 9263928131108611233456386413825527909414916) (by decide) (by decide)
  have ⟨hp22_1, hp22_2⟩ := mul_box_bounds hS11_lo hS11_hi hS33_lo hS33_hi (lo := 47199764567517536599337459641921199998388796) (hi := 47199764924288310346625291839134370828278800) (by decide) (by decide)
  have ⟨hs13sq_1, hs13sq_2⟩ := mul_box_bounds hS13_lo hS13_hi hS13_lo hS13_hi (lo := 46922236304307807343756497231540019916417796) (hi := 46922236372166684132118093657468816831756129) (by decide) (by decide)
  have ⟨hp12_1, hp12_2⟩ := mul_box_bounds hS11_lo hS11_hi hS23_lo hS23_hi (lo := 20903771842051680799499593569735152548246584) (hi := 20903772002536089780626505534605573232025420) (by decide) (by decide)
  have ⟨hq12_1, hq12_2⟩ := mul_box_bounds hS12_lo hS12_hi hS13_lo hS13_hi (lo := 20849082070355480081966112779173299819979656) (hi := 20849082126142690517727708563570421799187358) (by decide) (by decide)
  have hT11_lo : 10780578110045014055727113893642163656700 ≤ (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) := by omega
  have hT11_hi : (a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v) ≤ 10780688465294008974482468626535504380474 := by omega
  have hT22_lo : 277528195350852467219365984452383166632667 ≤ (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) := by omega
  have hT22_hi : (a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w) ≤ 277528619980503002868794607594350911861004 := by omega
  have hT12_lo : 54689715908990281771885006164730749059226 ≤ (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) := by omega
  have hT12_hi : (a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w) ≤ 54689932180609698660392755432273412045764 := by omega
  have ⟨hT11T22_1, hT11T22_2⟩ := mul_box_bounds hT11_lo hT11_hi hT22_lo hT22_hi (lo := 2991914387719696547595958124039301900094264437622001776184168924656989866393418900) (hi := 2991949592212773152875478374530280856147150057023484367504286523418787925419635896) (by decide) (by decide)
  have hT12sq := sq_box_upper hT12_lo hT12_hi (hi := 2990988681919688309174605025965203696521740329556480613708850841326864855630343696) (by decide)
  have hU11_eq := u11_lower_bound
  have hs3 :
      ((a * b - u * u) * (a * c - v * v) - (a * d - u * v) * (a * d - u * v)) *
      ((a * b - u * u) * (a * g - w * w) - (a * e - u * w) * (a * e - u * w)) -
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) *
      ((a * b - u * u) * (a * f - v * w) - (a * d - u * v) * (a * e - u * w)) > 0 := by omega
  exact sylvester_4x4_pos_def a b c g u v w d e f x y z t
    (by omega) (by omega) (by omega) hs3 hne

theorem weil_c2048003_4x4_rational_box_pos_def
    (D a b c g u v w d e f x y z t : Int)
    (hD : D > 0)
    (ha_lo : D * 1723744769332 ≤ a) (ha_hi : a ≤ D * 1723744769333)
    (hb_lo : D * 1519156978646 ≤ b) (hb_hi : b ≤ D * 1519156978647)
    (hc_lo : D * 1049542329669 ≤ c) (hc_hi : c ≤ D * 1049542329670)
    (hg_lo : D * 430551326311 ≤ g) (hg_hi : g ≤ D * 430551326312)
    (hu_lo : D * 1617953574481 ≤ u) (hu_hi : u ≤ D * 1617953574482)
    (hv_lo : D * 1341052744253 ≤ v) (hv_hi : v ≤ D * 1341052744254)
    (hw_lo : D * 829217931024 ≤ w) (hw_hi : w ≤ D * 829217931025)
    (hd_lo : D * 1260514195582 ≤ d) (hd_hi : d ≤ D * 1260514195583)
    (he_lo : D * 782300326748 ≤ e) (he_hi : e ≤ D * 782300326749)
    (hf_lo : D * 659139147069 ≤ f) (hf_hi : f ≤ D * 659139147070)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    quad4 a b c g u v w d e f x y z t > 0 := by
  obtain ⟨a', b', c', g', u', v', w', d', e', f',
    ⟨ha'0, ha'1⟩, ⟨hb'0, hb'1⟩, ⟨hc'0, hc'1⟩, ⟨hg'0, hg'1⟩,
    ⟨hu'0, hu'1⟩, ⟨hv'0, hv'1⟩, ⟨hw'0, hw'1⟩, ⟨hd'0, hd'1⟩, ⟨he'0, he'1⟩, ⟨hf'0, hf'1⟩,
    hge⟩ :=
    quad4_rational_box_ge_corner D
      1723744769332 1723744769333 a
      1519156978646 1519156978647 b
      1049542329669 1049542329670 c
      430551326311 430551326312 g
      1617953574481 1617953574482 u
      1341052744253 1341052744254 v
      829217931024 829217931025 w
      1260514195582 1260514195583 d
      782300326748 782300326749 e
      659139147069 659139147070 f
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
      ha'0 ha'1 hb'0 hb'1 hc'0 hc'1 hg'0 hg'1
      hu'0 hu'1 hv'0 hv'1 hw'0 hw'1 hd'0 hd'1
      he'0 he'1 hf'0 hf'1 hne
  have hDpos : D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t > 0 :=
    Int.mul_pos hD hcorner
  change D * quad4 a' b' c' g' u' v' w' d' e' f' x y z t ≤
    quad4 a b c g u v w d e f x y z t at hge
  omega

#print axioms weil_c2048003_4x4_rational_box_pos_def

end RiemannRationalBoxLiftC2048003
