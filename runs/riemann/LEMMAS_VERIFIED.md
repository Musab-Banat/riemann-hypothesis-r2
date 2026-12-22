# سجل الليّمات الموثّقة والعوائق المرفوضة (`runs/riemann/`)

> **بوابة الصدق الحرفية:** «لم أثبت المسألة»
> **النطاق المعزول:** `runs/riemann/` على الفرع `exp/riemann` في مستودع `Musab-Banat/riemann-hypothesis-r2` فقط (مع إصلاح `.github/workflows/riemann-ci.yml` بطلب مباشر من المستخدم).
> **بوابة Lean 4.36.0:** `0 sorry`، `0 admit`، `0 native_decide`، `0 bv_decide`، `0 _native.`، والمسلمات القياسية فقط `{propext, Classical.choice, Quot.sound}`.
> **تنبيه التدقيق النقدي (Red-Team `a72d214d` / `CI #9`):** كشف التدقيق أن السطر 21 من `.github/workflows/riemann-ci.yml` كان يصرّف `runs/riemann/lean/RiemannLiDelay.lean` وحده ويتجاهل الملفات الثمانية اللاحقة، وأن فحص `grep` في السطر 23 لم يشمل `_native\.` أو `native_decide` أو `bv_decide`. أُعيد تصنيف جميع الليّمات `#12–#36` إلى **`UNCOMPILED`** إلى أن يمر CI متعدد الملفات الفعلي على كل ملف!

## 1. الليّمات المصرّفة والمؤكدة فعليًا في CI (`#1`–`#11` — `11` ليّما خضراء فقط)

جميع الليّمات التالية وحدها هي المؤكدة فعليًا في تصريف `lean runs/riemann/lean/RiemannLiDelay.lean` مع `#print axioms` في GitHub Actions CI:

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتمادات |
| :-: | :--- | :--- | :--- | :---: | :--- |
| 1 | `li_amplification_numerator_identity` | `(h d g : Int) : (h + d)^2 + g^2 = ((h - d)^2 + g^2) + 4 * h * d` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | نواة `Int` |
| 2 | `li_amplification_strict_excess` | `(h d g : Int) (hh : h > 0) (hd : d > 0) : (h + d)^2 + g^2 > (h - d)^2 + g^2` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | `#1` |
| 3 | `li_modulus_conjugation_invariant` | `(x g : Int) : x^2 + (-g)^2 = x^2 + g^2` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | نواة `Int` |
| 4 | `li_excess_monotone_in_delta` | `(h d1 d2 : Int) (hh : h > 0) (hd : d1 < d2) : 4 * h * d1 < 4 * h * d2` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | نواة `Int` |
| 5 | `nat_succ_sq_ge_linear_theta` | `(k : Nat) : (k + 1)^2 ≥ 1 + 3 * k` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | استقراء `Nat` |
| 6 | `nat_sq_ge_linear_theta_bound` | `(n : Nat) (hn : n ≥ 1) : n^2 ≥ 1 + 3 * (n - 1)` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | `#5` |
| 7 | `weyl_perturbation_positivity` | `(lam_approx lam_exact err_bound : Int) (h_above : lam_approx > err_bound) (h_diff_lo : lam_approx - lam_exact ≤ err_bound) : lam_exact > 0` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | نواة `Int` (`omega`) |
| 8 | `int_sq_nonneg` | `(t : Int) : t * t ≥ 0` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | نواة `Int` |
| 9 | `int_sq_pos` | `(t : Int) (ht : t ≠ 0) : t * t > 0` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | نواة `Int` |
| 10 | `sylvester_2x2_quadratic_identity` | `(a b c x y : Int) : a * (a*x^2 + 2*b*x*y + c*y^2) = (a*x + b*y)^2 + (a*c - b^2)*y^2` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | نواة `Int` |
| 11 | `sylvester_2x2_pos_def` | `(a b c x y : Int) (ha : a > 0) (hdet : a*c - b^2 > 0) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannLiDelay.lean` | `CI Verified ✓` (`a8672db`) | `#8`, `#9`, `#10` |

## 2. الليّمات المعزولة غير المصرّفة بعد (`#12`–`#39` — **`UNCOMPILED`** بانتظار CI متعدد الملفات المصلح)

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتمادات |
| :-: | :--- | :--- | :--- | :---: | :--- |
| 12 | `schur_3x3_quadratic_identity` | `(a b c d e f x y z : Int) : a * quad3 a b c d e f x y z = (a*x + d*y + e*z)^2 + quad2 (a*b - d^2) (a*f - d*e) (a*c - e^2) y z` | `lean/RiemannSylvester3x3.lean` | **`UNCOMPILED`** | نواة `Int` |
| 13 | `m3_eq_a_mul_det3` | `(a b c d e f : Int) : (a*b - d^2)*(a*c - e^2) - (a*f - d*e)^2 = a * det3 a b c d e f` | `lean/RiemannSylvester3x3.lean` | **`UNCOMPILED`** | نواة `Int` |
| 14 | `sylvester_3x3_pos_def` | `(a b c d e f x y z : Int) (ha : a > 0) (hm2 : a*b - d^2 > 0) (hm3 : m3 > 0) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : quad3 a b c d e f x y z > 0` | `lean/RiemannSylvester3x3.lean` | **`UNCOMPILED`** | `#11` (مضمنة), `#12` |
| 15 | `cramer_2x2_x` | `(p q r s x y : Int) : (p*s - q*r)*x = s*(p*x + q*y) - q*(r*x + s*y)` | `lean/RiemannCongruencePosDef.lean` | **`UNCOMPILED`** | نواة `Int` |
| 16 | `cramer_2x2_y` | `(p q r s x y : Int) : (p*s - q*r)*y = p*(r*x + s*y) - r*(p*x + q*y)` | `lean/RiemannCongruencePosDef.lean` | **`UNCOMPILED`** | نواة `Int` |
| 17 | `invertible_2x2_injective_zero` | `(p q r s x y : Int) (hdet : p*s - q*r ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0) : p*x + q*y ≠ 0 ∨ r*x + s*y ≠ 0` | `lean/RiemannCongruencePosDef.lean` | **`UNCOMPILED`** | `#15`, `#16` |
| 18 | `congruence_preserves_pos_def_2x2` | `(Q : Int → Int → Int) (hQ : ∀ u v, (u ≠ 0 ∨ v ≠ 0) → Q u v > 0) (p q r s x y : Int) (hdet : p*s - q*r ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0) : Q (p*x + q*y) (r*x + s*y) > 0` | `lean/RiemannCongruencePosDef.lean` | **`UNCOMPILED`** | `#17` |
| 19 | `int_sq_le_sq_of_abs_le` | `(b B : Int) (hlo : -B ≤ b) (hhi : b ≤ B) : b * b ≤ B * B` | `lean/RiemannIntervalSylvester.lean` | **`UNCOMPILED`** | نواة `Int` |
| 20 | `int_mul_le_mul_of_nonneg` | `(a_lo a c_lo c : Int) (ha0 : a_lo ≥ 0) (hc0 : c_lo ≥ 0) (ha : a_lo ≤ a) (hc : c_lo ≤ c) : a_lo * c_lo ≤ a * c` | `lean/RiemannIntervalSylvester.lean` | **`UNCOMPILED`** | نواة `Int` |
| 21 | `interval_det2_pos` | `(a_lo a b B c_lo c : Int) ... (hdet_lo : a_lo * c_lo - B * B > 0) : a * c - b * b > 0` | `lean/RiemannIntervalSylvester.lean` | **`UNCOMPILED`** | `#19`, `#20` |
| 22 | `interval_sylvester_2x2_pos_def` | `(a_lo a b B c_lo c x y : Int) ... (hdet_lo : a_lo * c_lo - B * B > 0) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannIntervalSylvester.lean` | **`UNCOMPILED`** | `#11` (مضمنة), `#21` |
| 23 | `weil_c53_2x2_det_lower_bound` | `(78839 : Int) * 86698 - 82653 * 82653 = 3665213` | `lean/RiemannWeilC53Cert2x2.lean` | **`UNCOMPILED`** | نواة `Int` (`omega`) |
| 24 | `weil_c53_2x2_pos_def_certified` | `(a b c x y : Int) (ha : 78839 ≤ a) (hc : 86698 ≤ c) (hblo : -82653 ≤ b) (hbhi : b ≤ 82653) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannWeilC53Cert2x2.lean` | **`UNCOMPILED`** | `#22` (مضمنة), `#23` |
| 25 | `weil_c2003_3x3_m2_lower_bound` | `(7851650 : Int) * 12162806 - 9647959 * 9647959 = 2414982864219` | `lean/RiemannWeilC2003Cert3x3.lean` | **`UNCOMPILED`** | نواة `Int` (`omega`) |
| 26 | `weil_c2003_3x3_m3_lower_bound` | `(2414982864219 : Int) * 24230312801076 - 7649283455760^2 = 4252822701171387922044` | `lean/RiemannWeilC2003Cert3x3.lean` | **`UNCOMPILED`** | نواة `Int` (`omega`) |
| 27 | `weil_c2003_3x3_pos_def_certified` | `(a b c d e f x y z : Int) ... (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : quad3 a b c d e f x y z > 0` | `lean/RiemannWeilC2003Cert3x3.lean` | **`UNCOMPILED`** | `#14` (مضمنة), `#19`, `#20`, `#25`, `#26` |
| 28 | `sq_add4` | `(p q r s : Int) : (p + q + r + s)^2 = p^2 + q^2 + r^2 + s^2 + 2*(p*q) + ... + 2*(r*s)` | `lean/RiemannSylvester4x4.lean` | **`UNCOMPILED`** | نواة `Int` |
| 29 | `schur_4x4_quadratic_identity` | `(a b c g u v w d e f x y z t : Int) : a * quad4 ... = (a*x + u*y + v*z + w*t)^2 + quad3 (Schur_3x3) y z t` | `lean/RiemannSylvester4x4.lean` | **`UNCOMPILED`** | `#28` |
| 30 | `sylvester_4x4_pos_def` | `(a b c g u v w d e f x y z t : Int) (ha : a > 0) (hs1 hs2 hs3 > 0) (hne : x≠0∨y≠0∨z≠0∨t≠0) : quad4 ... > 0` | `lean/RiemannSylvester4x4.lean` | **`UNCOMPILED`** | `#14` (مضمنة), `#29` |
| 31 | `weil_c4001_4x4_s11_lower_bound` | `(17002188446 : Int) * 13774931766 - 15297202360^2 = 199585673534006036` | `lean/RiemannWeilC4001Cert4x4.lean` | **`UNCOMPILED`** | نواة `Int` (`omega`) |
| 32 | `weil_c4001_4x4_u11_lower_bound` | `T11_lo * T22_lo - T12_hi^2 = 28842855698385385567866880109436300739268406385334875130863576420` | `lean/RiemannWeilC4001Cert4x4.lean` | **`UNCOMPILED`** | نواة `Int` (`omega`) |
| 33 | `weil_c4001_4x4_pos_def_certified` | `(a b c g u v w d e f x y z t : Int) ... (hne : x≠0∨y≠0∨z≠0∨t≠0) : quad4 ... > 0` | `lean/RiemannWeilC4001Cert4x4.lean` | **`UNCOMPILED`** | `#30` (مضمنة), `#19`, `#20`, `#31`, `#32` |
| 34 | `weil_c8009_4x4_s11_lower_bound` | `(76748370427 : Int) * 99979603090 - 87501079111^2 = 16832767506273269109` | `lean/RiemannWeilC8009Cert4x4.lean` | **`UNCOMPILED`** | نواة `Int` (`omega`) |
| 35 | `weil_c8009_4x4_u11_lower_bound` | `T11_lo * T22_lo - T12_hi^2 = 74786709215731198900495545367271737639843333108415352929642629913804159` | `lean/RiemannWeilC8009Cert4x4.lean` | **`UNCOMPILED`** | نواة `Int` (`omega`) |
| 36 | `weil_c8009_4x4_pos_def_certified` | `(a b c g u v w d e f x y z t : Int) ... (hne : x≠0∨y≠0∨z≠0∨t≠0) : quad4 ... > 0` | `lean/RiemannWeilC8009Cert4x4.lean` | **`UNCOMPILED`** | `#30` (مضمنة), `#19`, `#20`, `#34`, `#35` |
| 37 | `int_mul_between_box` | `(D lo hi n p : Int) (hloh : lo ≤ hi) (hlo : D*lo ≤ n) (hhi : n ≤ D*hi) : ∃ m, lo ≤ m ∧ m ≤ hi ∧ (m=lo ∨ m=hi) ∧ D*(m*p) ≤ n*p` | `lean/RiemannRationalBoxLift.lean` | **`UNCOMPILED`** | نواة `Int` |
| 38 | `quad4_rational_box_ge_corner` | `(D ... : Int) : ∃ a'..f' ∈ [lo, hi], D * quad4 a'..f' x y z t ≤ quad4 a..f x y z t` | `lean/RiemannRationalBoxLift.lean` | **`UNCOMPILED`** | `#37` |
| 39 | `weil_c8009_4x4_rational_box_pos_def` | `(D a..f x y z t : Int) (hD : D > 0) (D*lo_ij ≤ n_ij ≤ D*hi_ij) (hne) : quad4 a..f x y z t > 0` | `lean/RiemannRationalBoxLift.lean` | **`UNCOMPILED`** | `#38`, `rfl`, `decide` |

## 3. العوائق والمسارات المرفوضة (لا تُكرَّر)

- **الاعتماد على بوابة CI أحادية الملف السابقة (`riemann-ci.yml` السطر 21–23 عند `a72d214d`) لتصريف الملفات الجديدة (مرفوض — تدقيق Red-Team):** كان سير العمل يصرّف `RiemannLiDelay.lean` فقط ويتجاهل الملفات الثمانية اللاحقة، كما غاب حظر `_native\.` و`native_decide` و`bv_decide` من `grep`. يجب التحليق على جميع `runs/riemann/lean/*.lean` والتحقق من مخرجات `#print axioms` لكل ملف.
- **الاكتفاء بالرؤوس الصحيحة (`2^10 = 1024`) دون رفع إلى الصندوق النسبي (مرفوض — تدقيق Red-Team):** الشهادات الصحيحة الضيقة `Int` لا تغطي القيم النسبية `n_ij / D` تلقائيًا إلا عبر مبرهنة رفع بمقام مشترك `D > 0` مثل `RiemannRationalBoxLift.lean`.
- **الخلط بين إيجابية مصفوفة فايل منتهية ($\kappa_2 \approx 2.66 \times 10^{46}$ عند $N=18$) وبين إثبات فرضية ريمان العامة (مرفوض — تدقيق Red-Team):** إيجابية أي مصفوفة فرعية منتهية $W_c^{(N)} \succ 0$ لا تبرهن $\mathrm{RH}$ ولا تُستخدم إلا كشهادة عددية محلية.
- **دقة `float64` / `eigvalsh` لمصفوفات غرام لفايل (`R3`):** تضيع الإشارة تحت ضجيج التقريب؛ يُستخدم `mpmath.eigsy` ومحددات سيلفستر و$LDL^T$ الفترِي بدقة $\ge 45$–$300$ خانة.
- **نافذة جيبية $C^0$ في المجال الترددي (`R5`) وأساسات جيب التمام $C^0$ (`R24`–`R26`):** ذيل أرخميدس البطيء، وتضخّم تكييف كارثي ($10^{17}$–$10^{20}\times$) وثغرات كشف دورية عمياء؛ استُبدلت بتكامل أرخميدس الزمني المتراص على $[0, 2L]$ وبأساس ليجندر الزوجي $C^1$ ($\phi_k(x)=P_{2k}(x/L)(1-(x/L)^2)^2$).
- **تقدير $\hat{c}_d = A_d(T_{\max}^4)$ في معيار القوة الرابعة (`R9`–`R10`):** يفرض $R_d(T_{\max}^4)=0$ قسرًا ويخفض $S_d(T)/T^2$ بـ `26.9%`–`31.4%`؛ يجب فصل الأفق المرجعي $Y_{\text{ref}} \gg T_{\text{eval}}^4$ أو الحساب التحليلي عبر دوال Dirichlet $L$ (`R19`).
- **التخميد الحدّي المفرط $C^3$ ($\cos^4$) أو المستطيل $C^{-1}$ أو $C^0$ عند $c=53$ (`R11`–`R13`):** أسوأ من $C^1$ Hann بـ `12.67×`–`112.32×`.
- **إعادة التعامُد $L^2([-L,L])$ لخفض $\kappa$ (`R14` — مُدحَض):** رفعت $\kappa$ بـ `88.59×`؛ التلاشي الطيفي جوهري لمؤثر فايل المتراص.
- **التكامل الفترِي منخفض الرتبة في `mpmath.iv` (`R15`):** أُغلق نهائيًا بعزوم أحاديات أرخميدية شاملة (`R29`–`R33`) خفضت العرض إلى `1.27e-116` وصدّقت $W_{8009, C^1\text{-Leg}}^{(18)} \succ 0$ (`1,056` قوة أولية).
- **مقارنة الفترات فائقة الدقة مع سلاسل JSON مقربة إلى 6 خانات (`R16`):** يُقارن الاحتواء دائمًا ضد حساب مرجعي كامل الدقة (`dps >= 65`).
- **استقراء قانون القوة الرتيب لـ $\kappa(L)$ عبر الأصفار العقدية (`R21`–`R23`):** يفشل عند العبور فوق عقد $\hat{\phi}(\gamma)$؛ يجب اختبار $L$ عند قطع أولي صريح.
- **تفاؤل اقتطاع الطيف حتى عند $M=250$ صفرًا (`R28`–`R34`):** كشف عكس المصفوفة الأولية الدقيقة $W_{\mathrm{prime}}$ في `R34` (بلا أي خطأ اقتطاع أصفار) أن حتى `M=250` صفرًا ($\gamma_{250}=470.77$) بالغ في `gamma_last` بمقدار **`+3.50`** لكلٍّ من `N=16` (`195.75` مقابل الدقيق `192.25`) و`N=18` (`209.75` مقابل الدقيق `206.25`) لأن $W_{\mathrm{spec}} \preceq W_{\mathrm{prime}}$ يضخّم $W^{-1}$، بينما بقي `gamma_first` ثابتًا تمامًا (`151.75` و`176.25`، `0.000%`). يجب اعتماد عكس $W_{\mathrm{prime}}$ مباشرةً كمعيار مرجعي وحيد لأفق الكشف مستقبلًا.
- **دقة `dps=15` لحساب معاملات لي $\lambda_n$ (`R2`) وفحص الشبكة الخشنة لأزواج ليهمر `#6709/#6710` (`R2`):** فشل عددي كارثي؛ يلزم `dps >= 80` وفحص فترِي معتمد (ARB/FLINT).
