# سجل الليّمات الموثّقة والعوائق المرفوضة (`runs/riemann/`)

> **بوابة الصدق الحرفية:** «لم أثبت المسألة»
> **النطاق المعزول:** `runs/riemann/` على الفرع `exp/riemann` في مستودع `Musab-Banat/riemann-hypothesis-r2` فقط (مع إصلاح `.github/workflows/riemann-ci.yml` بطلب مباشر من المستخدم).
> **بوابة Lean 4.36.0:** `0 sorry`، `0 admit`، `0 native_decide`، `0 bv_decide`، `0 _native.`، والقائمة البيضاء للمسلمات القياسية فقط `{propext, Classical.choice, Quot.sound}`.
> **نتيجة `CI #21` (`f0d9a0b`، run `51163655096`):** نجحت جميع ملفات `runs/riemann/lean/*.lean` الثلاثة عشر (**`13/13` ملفات / `52` مبرهنة عامة / `44` ليّما مسجلة**) بنسبة `100%` في Lean 4.36.0 ضمن القائمة البيضاء للمسلمات `{propext, Classical.choice, Quot.sound}`، بما فيها الرفع الكامل للصندوق النسبي عند `c = 32003` (`3,507` قوة أولية) وعند `c = 16001` (`1,921` قوة أولية).

## 1. الليّمات المصرّفة والمؤكدة فعليًا في `CI #12` (`2ff3291b`)

جميع الليّمات التالية اجتازت التصريف الفعلي في Lean 4.36.0 و`#print axioms` ضمن القائمة البيضاء `[propext, Quot.sound]` في `CI #12` (`2ff3291b`):

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتمادات |
| :-: | :--- | :--- | :--- | :---: | :--- |
| 1 | `li_amplification_numerator_identity` | `(h d g : Int) : (h + d)^2 + g^2 = ((h - d)^2 + g^2) + 4 * h * d` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 2 | `li_amplification_strict_excess` | `(h d g : Int) (hh : h > 0) (hd : d > 0) : (h + d)^2 + g^2 > (h - d)^2 + g^2` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | `#1` |
| 3 | `li_modulus_conjugation_invariant` | `(x g : Int) : x^2 + (-g)^2 = x^2 + g^2` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 4 | `li_excess_monotone_in_delta` | `(h d1 d2 : Int) (hh : h > 0) (hd : d1 < d2) : 4 * h * d1 < 4 * h * d2` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 5 | `nat_succ_sq_ge_linear_theta` | `(k : Nat) : (k + 1)^2 ≥ 1 + 3 * k` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | استقراء `Nat` |
| 6 | `nat_sq_ge_linear_theta_bound` | `(n : Nat) (hn : n ≥ 1) : n^2 ≥ 1 + 3 * (n - 1)` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | `#5` |
| 7 | `weyl_perturbation_positivity` | `(lam_approx lam_exact err_bound : Int) (h_above : lam_approx > err_bound) (h_diff_lo : lam_approx - lam_exact ≤ err_bound) : lam_exact > 0` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` (`omega`) |
| 8 | `int_sq_nonneg` | `(t : Int) : t * t ≥ 0` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 9 | `int_sq_pos` | `(t : Int) (ht : t ≠ 0) : t * t > 0` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 10 | `sylvester_2x2_quadratic_identity` | `(a b c x y : Int) : a * (a*x^2 + 2*b*x*y + c*y^2) = (a*x + b*y)^2 + (a*c - b^2)*y^2` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 11 | `sylvester_2x2_pos_def` | `(a b c x y : Int) (ha : a > 0) (hdet : a*c - b^2 > 0) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannLiDelay.lean` | `CI #12 ✓` (`2ff3291b`) | `#8`, `#9`, `#10` |
| 12 | `cramer_2x2_x` | `(p q r s x y : Int) : (p*s - q*r)*x = s*(p*x + q*y) - q*(r*x + s*y)` | `lean/RiemannCongruencePosDef.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 13 | `cramer_2x2_y` | `(p q r s x y : Int) : (p*s - q*r)*y = p*(r*x + s*y) - r*(p*x + q*y)` | `lean/RiemannCongruencePosDef.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 14 | `invertible_2x2_injective_zero` | `(p q r s x y : Int) (hdet : p*s - q*r ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0) : p*x + q*y ≠ 0 ∨ r*x + s*y ≠ 0` | `lean/RiemannCongruencePosDef.lean` | `CI #12 ✓` (`2ff3291b`) | `#12`, `#13` |
| 15 | `congruence_preserves_pos_def_2x2` | `(Q : Int → Int → Int) (hQ : ∀ u v, (u ≠ 0 ∨ v ≠ 0) → Q u v > 0) (p q r s x y : Int) (hdet : p*s - q*r ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0) : Q (p*x + q*y) (r*x + s*y) > 0` | `lean/RiemannCongruencePosDef.lean` | `CI #12 ✓` (`2ff3291b`) | `#14` |
| 16 | `int_sq_le_sq_of_abs_le` | `(b B : Int) (hlo : -B ≤ b) (hhi : b ≤ B) : b * b ≤ B * B` | `lean/RiemannIntervalSylvester.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 17 | `int_mul_le_mul_of_nonneg` | `(a_lo a c_lo c : Int) (ha0 : a_lo ≥ 0) (hc0 : c_lo ≥ 0) (ha : a_lo ≤ a) (hc : c_lo ≤ c) : a_lo * c_lo ≤ a * c` | `lean/RiemannIntervalSylvester.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` |
| 18 | `interval_det2_pos` | `(a_lo a b B c_lo c : Int) ... (hdet_lo : a_lo * c_lo - B * B > 0) : a * c - b * b > 0` | `lean/RiemannIntervalSylvester.lean` | `CI #12 ✓` (`2ff3291b`) | `#16`, `#17` |
| 19 | `interval_sylvester_2x2_pos_def` | `(a_lo a b B c_lo c x y : Int) ... (hdet_lo : a_lo * c_lo - B * B > 0) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannIntervalSylvester.lean` | `CI #12 ✓` (`2ff3291b`) | `#11` (مضمنة), `#18` |
| 20 | `weil_c53_2x2_det_lower_bound` | `(78839 : Int) * 86698 - 82653 * 82653 = 3665213` | `lean/RiemannWeilC53Cert2x2.lean` | `CI #12 ✓` (`2ff3291b`) | نواة `Int` (`omega`) |
| 21 | `weil_c53_2x2_pos_def_certified` | `(a b c x y : Int) (ha : 78839 ≤ a) (hc : 86698 ≤ c) (hblo : -82653 ≤ b) (hbhi : b ≤ 82653) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannWeilC53Cert2x2.lean` | `CI #12 ✓` (`2ff3291b`) | `#19` (مضمنة), `#20` |

## 2. الليّمات المرقّاة والمؤكدة فعليًا في `CI #18`–`CI #21` (`13/13` ملفات — `52` مبرهنة عامة خضراء)

*(جميع الملفات الثلاثة عشر نجحت في `CI #21` عند `f0d9a0b`، run `51163655096` ضمن قائمة المسلمات البيضاء دون أي `sorryAx`.)*

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتمادات |
| :-: | :--- | :--- | :--- | :---: | :--- |
| 22 | `schur_3x3_quadratic_identity` | `(a b c d e f x y z : Int) : a * quad3 ... = (a*x + d*y + e*z)^2 + quad2 (...) y z` | `lean/RiemannSylvester3x3.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 23 | `m3_eq_a_mul_det3` | `(a b c d e f : Int) : (a*b - d^2)*(a*c - e^2) - (a*f - d*e)^2 = a * det3 ...` | `lean/RiemannSylvester3x3.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 24 | `sylvester_3x3_pos_def` | `(a b c d e f x y z : Int) (ha hm2 hm3 > 0) (hne) : quad3 ... > 0` | `lean/RiemannSylvester3x3.lean` | `CI #18 ✓` (`b4343f1`) | `#11` (مضمنة), `#22` |
| 25 | `weil_c2003_3x3_m2_lower_bound` | `(7851650 : Int) * 12162806 - 9647959^2 = 2414982864219` | `lean/RiemannWeilC2003Cert3x3.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 26 | `weil_c2003_3x3_m3_lower_bound` | `(2414982864219 : Int) * 24230312801076 - 7649283455760^2 = 4252822701171387922044` | `lean/RiemannWeilC2003Cert3x3.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 27 | `weil_c2003_3x3_pos_def_certified` | `(a b c d e f x y z : Int) ... (hne) : quad3 ... > 0` | `lean/RiemannWeilC2003Cert3x3.lean` | `CI #18 ✓` (`b4343f1`) | `#24`, `#25`, `#26` |
| 28 | `sq_add4` | `(p q r s : Int) : (p + q + r + s)^2 = p^2 + q^2 + r^2 + s^2 + ...` | `lean/RiemannSylvester4x4.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 29 | `schur_4x4_quadratic_identity` | `(a b c g u v w d e f x y z t : Int) : a * quad4 ... = (a*x + u*y + v*z + w*t)^2 + quad3 (...) y z t` | `lean/RiemannSylvester4x4.lean` | `CI #18 ✓` (`b4343f1`) | `#28` |
| 30 | `sylvester_4x4_pos_def` | `(a b c g u v w d e f x y z t : Int) (ha hs1 hs2 hs3 > 0) (hne) : quad4 ... > 0` | `lean/RiemannSylvester4x4.lean` | `CI #18 ✓` (`b4343f1`) | `#24`, `#29` |
| 31 | `weil_c4001_4x4_s11_lower_bound` | `(17002188446 : Int) * 13774931766 - 15297202360^2 = 199585673534006036` | `lean/RiemannWeilC4001Cert4x4.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 32 | `weil_c4001_4x4_u11_lower_bound` | `T11_lo * T22_lo - T12_hi^2 = 28842855698385385567866880109436300739268406385334875130863576420` | `lean/RiemannWeilC4001Cert4x4.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 33 | `weil_c4001_4x4_pos_def_certified` | `(a b c g u v w d e f x y z t : Int) ... (hne) : quad4 ... > 0` | `lean/RiemannWeilC4001Cert4x4.lean` | `CI #18 ✓` (`b4343f1`) | `#30`, `#31`, `#32` |
| 34 | `weil_c8009_4x4_s11_lower_bound` | `(76748370427 : Int) * 99979603090 - 87501079111^2 = 16832767506273269109` | `lean/RiemannWeilC8009Cert4x4.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 35 | `weil_c8009_4x4_u11_lower_bound` | `T11_lo * T22_lo - T12_hi^2 = 74786709215731198900495545367271737639843333108415352929642629913804159` | `lean/RiemannWeilC8009Cert4x4.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 36 | `weil_c8009_4x4_pos_def_certified` | `(a b c g u v w d e f x y z t : Int) ... (hne) : quad4 ... > 0` | `lean/RiemannWeilC8009Cert4x4.lean` | `CI #18 ✓` (`b4343f1`) | `#30`, `#34`, `#35` |
| 37 | `int_mul_between_box` | `(D lo hi n p : Int) (hloh : lo ≤ hi) (hlo : D*lo ≤ n) (hhi : n ≤ D*hi) : ∃ m, lo ≤ m ∧ m ≤ hi ∧ (m=lo ∨ m=hi) ∧ D*(m*p) ≤ n*p` | `lean/RiemannRationalBoxLift.lean` | `CI #18 ✓` (`b4343f1`) | نواة `Int` |
| 38 | `quad4_rational_box_ge_corner` | `(D ... : Int) : ∃ a'..f' ∈ [lo, hi], D * quad4 a'..f' x y z t ≤ quad4 a..f x y z t` | `lean/RiemannRationalBoxLift.lean` | `CI #18 ✓` (`b4343f1`) | `#37` |
| 39 | `weil_c8009_4x4_rational_box_pos_def` | `(D a..f x y z t : Int) (hD : D > 0) (D*lo_ij ≤ n_ij ≤ D*hi_ij) (hne) : quad4 a..f x y z t > 0` | `lean/RiemannRationalBoxLift.lean` | `CI #18 ✓` (`b4343f1`) | `#38`, `#36` |
| 40 | `weil_c16001_4x4_s11_lower_bound` | `(57823842964 : Int) * 44142820408 - 50297702123^2 = 22648676406207702183` | `lean/RiemannWeilC16001Cert4x4.lean` | `CI #19 ✓` (`062506b`) | نواة `Int` |
| 41 | `weil_c16001_4x4_u11_lower_bound` | `T11_lo * T22_lo - T12_abs_hi^2 = 31454875269646155299628988097382574365021024255357611949381729422078400` | `lean/RiemannWeilC16001Cert4x4.lean` | `CI #19 ✓` (`062506b`) | نواة `Int` |
| 42 | `weil_c16001_4x4_pos_def_certified` | `(a b c g u v w d e f x y z t : Int) ... (hne) : quad4 ... > 0` (أول شهادة `c > 10^4`، `1,921` قوة أولية، مع معالجة إشارات `w < 0, e < 0`) | `lean/RiemannWeilC16001Cert4x4.lean` | `CI #19 ✓` (`062506b`) | `#30`, `#40`, `#41` |
| 43 | `weil_c16001_4x4_rational_box_pos_def` | `(D a..f x y z t : Int) (hD : D > 0) (D*lo_ij ≤ n_ij ≤ D*hi_ij) (hne) : quad4 a..f x y z t > 0` (رفع الصندوق النسبي الكامل لـ `c = 16001` مع `w < 0, e < 0`) | `lean/RiemannRationalBoxLiftC16001.lean` | `CI #20 ✓` (`55d9875`) | `#37`, `#38`, `#42` |
| 44 | `weil_c32003_4x4_rational_box_pos_def` | `(D a..f x y z t : Int) (hD : D > 0) (D*lo_ij ≤ n_ij ≤ D*hi_ij) (hne) : quad4 a..f x y z t > 0` (أول شهادة `c > 3×10^4`، `3,507` قوة أولية، رفع الصندوق النسبي الكامل مباشرةً؛ يتضمن أيضًا `int_mul_between_box` و`quad4_rational_box_ge_corner`) | `lean/RiemannRationalBoxLiftC32003.lean` | `CI #21 ✓` (`f0d9a0b`) | `#37`, `#38`, `#30` |
| 45 | `quad4_scale_vec` | `(a b c g u v w d e f k x y z t : Int) : quad4 ... (k*x) (k*y) (k*z) (k*t) = (k*k) * quad4 ... x y z t` (تجانس الشكل التربيعي لإغلاق التعميم من `ℤ⁴` إلى `ℚ⁴`) | `lean/RiemannRationalBoxLift.lean` | `CI #23 ✓` (`b54793d`) | `RiemannWeilC8009Cert4x4.quad4` |
| 46 | `quad4_pos_of_scaled_vec` | `(a b c g u v w d e f k x y z t : Int) (hk : k ≠ 0) (hpos : quad4 ... (k*v) > 0) : quad4 ... v > 0` (نزول الإيجابية الصارمة من `ℤ⁴` إلى `ℚ⁴`) | `lean/RiemannRationalBoxLift.lean` | `CI #23 ✓` (`b54793d`) | `#45` |
| 47 | `int_mul_lower_ge_min4` | `(a_lo a a_hi b_lo b b_hi : Int) : intMin (intMin (a_lo*b_lo) (a_lo*b_hi)) (intMin (a_hi*b_lo) (a_hi*b_hi)) ≤ a * b` (حصر سفلي رباعي الرؤوس للضرب العابر للصفر) | `lean/RiemannIntervalMulBounds.lean` | `CI #24 ✓` (`be44943`) | نواة `Int` |
| 48 | `int_mul_upper_le_max4` | `(a_lo a a_hi b_lo b b_hi : Int) : a * b ≤ intMax (intMax (a_lo*b_lo) (a_lo*b_hi)) (intMax (a_hi*b_lo) (a_hi*b_hi))` (حصر علوي رباعي الرؤوس للضرب العابر للصفر) | `lean/RiemannIntervalMulBounds.lean` | `CI #24 ✓` (`be44943`) | نواة `Int` |
| 49 | `int_mul_bounds_box` | `(a_lo a a_hi b_lo b b_hi : Int) : min4 ≤ a * b ∧ a * b ≤ max4` (إغلاق عائق R39 للفترات العابرة للصفر `lo < 0 < hi`) | `lean/RiemannIntervalMulBounds.lean` | `CI #24 ✓` (`be44943`) | `#47`, `#48` |
| 50 | `int_sq_bounds_box` | `(a_lo a a_hi : Int) : 0 ≤ a * a ∧ a * a ≤ intMax (a_lo*a_lo) (a_hi*a_hi)` (حصر التربيع للفترات العابرة للصفر) | `lean/RiemannIntervalMulBounds.lean` | `CI #24 ✓` (`be44943`) | نواة `Int` |
| 51 | `weil_c64007_4x4_s11_lower_bound` | `S11_lo = 1539538306665152604 > 0` (`c = 64007`, `6,505` قوة أولية) | `lean/RiemannRationalBoxLiftC64007.lean` | `CI #27 ✓` (`7b52bb8`) | نواة `Int` |
| 52 | `weil_c64007_4x4_u11_lower_bound` | `U11_lo = 164353449797756751994588836762656814059444572490606411291629382131 > 0` | `lean/RiemannRationalBoxLiftC64007.lean` | `CI #27 ✓` (`7b52bb8`) | نواة `Int` |
| 53 | `weil_c64007_4x4_pos_def_certified` | `(a..f x y z t : Int) ... (hne) : quad4 ... > 0` (تغطية الإشارات السالبة الثلاث `v, w, e < 0` عبر `#49`, `#50` دون تكرار نواة شور) | `lean/RiemannRationalBoxLiftC64007.lean` | `CI #27 ✓` (`7b52bb8`) | `#30`, `#49`, `#50`, `#51`, `#52` |
| 54 | `weil_c64007_4x4_rational_box_pos_def` | `(D a..f x y z t : Int) (hD : D > 0) (D*lo_ij ≤ n_ij ≤ D*hi_ij) (hne) : quad4 ... > 0` (أول شهادة `c > 6×10^4` بدون تكرار كود عبر استيراد `RiemannSylvester4x4` + `RiemannIntervalMulBounds` + `RiemannRationalBoxLift`) | `lean/RiemannRationalBoxLiftC64007.lean` | `CI #27 ✓` (`7b52bb8`) | `#38`, `#53` |
## 3. العوائق والمسارات المرفوضة (لا تُكرَّر)
- **الاعتماد على مقياس صندوق صحيح `10^18` في شهادات شور الفترية عند تكييف $\kappa_2(N=4) \ge 7.6 \times 10^{10}$ (مُدحَض — `R42` عند $c = 128021$):** رغم إيجابية جميع الرؤوس الـ `1024/1024` و`50,000/50,000` اختبارًا للصندوق النسبي عند `10^18`، يفشل حد شور الفترِي (`U11_lo_positive = false`) بسبب تأثير التغليف الفترِي (interval wrapping)؛ ويُغلق العائق برفع المقياس إلى `10^20` حيث يعود `U11_lo_positive = true` ($U_{11,\text{lo}} \approx 9.86 \times 10^{81}$).
- **ادعاء التعميم إلى $\mathbb{Q}^4$ دون برهان التجانس المتجهي `quad4_scale_vec` و`quad4_pos_of_scaled_vec` (مرفوض — تدقيق Red-Team):** إثبات الإيجابية على $\mathbb{Z}^4$ لا يعمم تلقائيًا إلى $\mathbb{Q}^4$ إلا بعد إثبات `quad4 (k*v) = (k*k) * quad4 v` ونزول الإيجابية عند `k ≠ 0`؛ أُغلق بـ `#45` و`#46` مع إزالة ~400 سطر مكرر عبر `import RiemannWeilC8009Cert4x4`.
- **تعديل ملفات `.lean` دون تحديث `MANIFEST.sha256` أو دون تشغيل `sha256sum -c` في CI (مرفوض — تدقيق Red-Team):** يؤدي إلى كسر سلامة الحزمة بعد تعديل الملفات (`60e1a164`، `bda1ca3e`)؛ أُغلق بإعادة توليد `MANIFEST.sha256` للملفات الـ 59 المتعقَّبة على GitHub وتفعيل `sha256sum -c` إلزاميًا داخل `riemann-ci.yml`.
- **الاعتماد على بوابة CI أحادية الملف السابقة (`riemann-ci.yml` السطر 21–23 عند `a72d214d`) لتصريف الملفات الجديدة (مرفوض — تدقيق Red-Team):** كان سير العمل يصرّف `RiemannLiDelay.lean` فقط ويتجاهل الملفات اللاحقة؛ أُغلق في `CI #12` الذي كشف أخطاء تكتيك مخفية في `6/10` ملفات.
- **الاكتفاء بالرؤوس الصحيحة (`2^10 = 1024`) دون رفع إلى الصندوق النسبي (مرفوض — تدقيق Red-Team):** الشهادات الصحيحة الضيقة `Int` لا تغطي القيم النسبية `n_ij / D` تلقائيًا إلا عبر مبرهنة رفع بمقام مشترك `D > 0` مثل `RiemannRationalBoxLift.lean` و`RiemannRationalBoxLiftC16001.lean` و`RiemannRationalBoxLiftC32003.lean`.
- **تطبيق `int_mul_le_mul_of_nonneg` أو النفي البسيط على فترة عابرة للصفر (`lo < 0 < hi`) داخل مكملات شور `S_ij` (مرفوض — تدقيق `R39`):** رغم أن `quad4_rational_box_ge_corner` يعمل دون أي قيود إشارة، فإن برهان الرؤوس الداخلي ينكسر إذا عبرت أي فترة خارج-قطرية الصفر؛ عند حدوث ذلك في قطوع أكبر يجب استخدام ليّما حصر الضرب رباعية الرؤوس `int_mul_bounds_box` في نواة Lean 4.36.0.
- **الخلط بين إيجابية مصفوفة فايل منتهية ($\kappa_2 \approx 2.66 \times 10^{46}$ عند $N=18$) وبين إثبات فرضية ريمان العامة (مرفوض — تدقيق Red-Team):** إيجابية أي مصفوفة فرعية منتهية $W_c^{(N)} \succ 0$ لا تبرهن $\mathrm{RH}$ ولا تُستخدم إلا كشهادة عددية محلية.
- **استخدام `simp only [quad2/quad3, two_mul_sub_assoc, Int.sub_mul, Int.mul_assoc]` غير المكتمل في هويات شور (مرفوض — `CI #12`):** يترك `Int.mul_assoc` غير مطبّق في مواضع داخلية ويولّد هدفًا غير مغلق (`sorryAx` اصطناعي)؛ يُستخدم `unfold` + `rw` صريح لكل حد.
- **دقة `float64` / `eigvalsh` لمصفوفات غرام لفايل (`R3`):** تضيع الإشارة تحت ضجيج التقريب؛ يُستخدم `mpmath.eigsy` ومحددات سيلفستر و$LDL^T$ الفترِي بدقة $\ge 45$–$300$ خانة.
- **نافذة جيبية $C^0$ في المجال الترددي (`R5`) وأساسات جيب التمام $C^0$ (`R24`–`R26`):** ذيل أرخميدس البطيء، وتضخّم تكييف كارثي ($10^{17}$–$10^{20}\times$) وثغرات كشف دورية عمياء؛ استُبدلت بتكامل أرخميدس الزمني المتراص على $[0, 2L]$ وبأساس ليجندر الزوجي $C^1$ ($\phi_k(x)=P_{2k}(x/L)(1-(x/L)^2)^2$).
- **تقدير $\hat{c}_d = A_d(T_{\max}^4)$ في معيار القوة الرابعة (`R9`–`R10`):** يفرض $R_d(T_{\max}^4)=0$ قسرًا ويخفض $S_d(T)/T^2$ بـ `26.9%`–`31.4%`؛ يجب فصل الأفق المرجعي $Y_{\text{ref}} \gg T_{\text{eval}}^4$ أو الحساب التحليلي عبر دوال Dirichlet $L$ (`R19`).
- **الاعتماد على مقدّرات تجريبية مستقلة عن $T_{\max}$ (مثل log-Hann أو block-Jackknife) لـ $c_d$ على نافذة $Y_1 \le T^4$ في معيار القوة الرابعة $S_d(T)/T^2$ (مُدحَض — `R38`):** لأن $S_d(T)/T^2$ يضخّم أي خطأ $\delta c_d$ بمقدار $T^2$، فإن أي نافذة تجريبية عند $Y_1 \le T^4$ تحمل تذبذبًا أوليًا من رتبة $O(Y_1^{-1/2}) = O(T^{-2})$ يُنتج خطأً غير قابل للاختزال من رتبة $O(1)$ ويقلب الإشارة (`Q=12, T=35, [10^5, 10^6]`: خطأ `d=7` الطرفي `203.1%` مع قلب إشارة، وخطأ `d=11` بـ log-Hann `265.6%` وبـ block-Jackknife `174.0%` مع قلب إشارة وفشل تغطية `2σ`). لا بديل عن $c_d^{\text{exact}}$ التحليلي (عبر دوال Dirichlet $L$) أو أفق تجريبي $Y_{\text{ref}} \gtrsim 10^2 T^4$.
- **التخميد الحدّي المفرط $C^3$ ($\cos^4$) أو المستطيل $C^{-1}$ أو $C^0$ عند $c=53$ (`R11`–`R13`):** أسوأ من $C^1$ Hann بـ `12.67×`–`112.32×`.
- **إعادة التعامُد $L^2([-L,L])$ لخفض $\kappa$ (`R14` — مُدحَض):** رفعت $\kappa$ بـ `88.59×`؛ التلاشي الطيفي جوهري لمؤثر فايل المتراص.
- **التكامل الفترِي منخفض الرتبة في `mpmath.iv` (`R15`):** أُغلق نهائيًا بعزوم أحاديات أرخميدية شاملة (`R29`–`R33`) خفضت العرض إلى `1.27e-116` وصدّقت $W_{8009, C^1\text{-Leg}}^{(18)} \succ 0$ (`1,056` قوة أولية).
- **مقارنة الفترات فائقة الدقة مع سلاسل JSON مقربة إلى 6 خانات (`R16`):** يُقارن الاحتواء دائمًا ضد حساب مرجعي كامل الدقة (`dps >= 65`).
- **استقراء قانون القوة الرتيب لـ $\kappa(L)$ عبر الأصفار العقدية (`R21`–`R23`):** يفشل عند العبور فوق عقد $\hat{\phi}(\gamma)$؛ يجب اختبار $L$ عند قطع أولي صريح.
- **تفاؤل اقتطاع الطيف حتى عند $M=250$ صفرًا (`R28`–`R34`):** كشف عكس $W_{\mathrm{prime}}$ في `R34` أن `M=250` بالغ في `gamma_last` بـ `+3.50`؛ يُعتمد عكس $W_{\mathrm{prime}}$ مباشرةً كمعيار مرجعي وحيد لأفق الكشف.
- **دقة `dps=15` لحساب معاملات لي $\lambda_n$ (`R2`) وفحص الشبكة الخشنة لأزواج ليهمر `#6709/#6710` (`R2`):** فشل عددي كارثي؛ يلزم `dps >= 80` وفحص فترِي معتمد (ARB/FLINT).
- **فرضية أن التلاشي الأسي (~2.3–2.6 خانة/بُعد) في $W_{8009}, W_{16001}$ ناتج عن سوء تكييف أساس $C^1$-ليجندر ويمكن إزالته بالتعامُد في $L^2$ أو $H^1$ (مُدحَض — `R37`):** أثبتت مسألة القيم الذاتية المعمّمة $W v = \lambda G v$ (دقة 120 خانة حسابيًا و80 خانة طيفيًا) أن التعامُد في $L^2$ يحافظ على التلاشي (`-2.2702` خانة/بُعد عند `c=8009` و`-2.4554` عند `c=16001`) بل يرفع $\kappa_2$ (`1.06e30 -> 4.69e34` عند `N=12`)، وهو تلاشي جوهري متسق مع تركّز نطاق الفجوة دون حد نايكويست لـ Slepian وحدود Connes–Kastoris (`arXiv:2612.11934v1`).
