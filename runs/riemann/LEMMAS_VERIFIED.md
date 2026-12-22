# سجل الليّمات الموثّقة والعوائق المرفوضة (`runs/riemann/`)

> **بوابة الصدق الحرفية:** «لم أثبت المسألة»
> **النطاق المعزول:** `runs/riemann/` على الفرع `exp/riemann` في مستودع `Musab-Banat/riemann-hypothesis-r2` فقط.
> **بوابة Lean 4.36.0:** `0 sorry`، `0 admit`، `0 native_decide`، `0 bv_decide`، والمسلمات القياسية فقط `{propext, Classical.choice, Quot.sound}`.
> **الاستخدام:** يُراجع هذا السجل **قبل كل جولة** لإعادة البناء فوق الليّمات المصرّفة ومنع تكرار العوائق المرفوضة.

## 1. الليّمات المصرّفة والمؤكدة في CI (`#1`–`#5` — `24` ليّما خضراء)

جميع الليّمات التالية نقية في نواة Lean 4.36.0 الخالصة دون `import` أو Mathlib، واجتازت `#print axioms` بنجاح في GitHub Actions CI:

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتمادات |
| :-: | :--- | :--- | :--- | :---: | :--- |
| 1 | `li_amplification_numerator_identity` | `(h d g : Int) : (h + d)^2 + g^2 = ((h - d)^2 + g^2) + 4 * h * d` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | نواة `Int` |
| 2 | `li_amplification_strict_excess` | `(h d g : Int) (hh : h > 0) (hd : d > 0) : (h + d)^2 + g^2 > (h - d)^2 + g^2` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | `#1` |
| 3 | `li_modulus_conjugation_invariant` | `(x g : Int) : x^2 + (-g)^2 = x^2 + g^2` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | نواة `Int` |
| 4 | `li_excess_monotone_in_delta` | `(h d1 d2 : Int) (hh : h > 0) (hd : d1 < d2) : 4 * h * d1 < 4 * h * d2` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | نواة `Int` |
| 5 | `nat_succ_sq_ge_linear_theta` | `(k : Nat) : (k + 1)^2 ≥ 1 + 3 * k` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | استقراء `Nat` |
| 6 | `nat_sq_ge_linear_theta_bound` | `(n : Nat) (hn : n ≥ 1) : n^2 ≥ 1 + 3 * (n - 1)` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | `#5` |
| 7 | `weyl_perturbation_positivity` | `(lam_approx lam_exact err_bound : Int) (h_above : lam_approx > err_bound) (h_diff_lo : lam_approx - lam_exact ≤ err_bound) : lam_exact > 0` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | نواة `Int` (`omega`) |
| 8 | `int_sq_nonneg` | `(t : Int) : t * t ≥ 0` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | نواة `Int` |
| 9 | `int_sq_pos` | `(t : Int) (ht : t ≠ 0) : t * t > 0` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | نواة `Int` |
| 10 | `sylvester_2x2_quadratic_identity` | `(a b c x y : Int) : a * (a*x^2 + 2*b*x*y + c*y^2) = (a*x + b*y)^2 + (a*c - b^2)*y^2` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | نواة `Int` |
| 11 | `sylvester_2x2_pos_def` | `(a b c x y : Int) (ha : a > 0) (hdet : a*c - b^2 > 0) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannLiDelay.lean` | `CI #1 ✓` (`a8672db`) | `#8`, `#9`, `#10` |
| 12 | `schur_3x3_quadratic_identity` | `(a b c d e f x y z : Int) : a * quad3 a b c d e f x y z = (a*x + d*y + e*z)^2 + quad2 (a*b - d^2) (a*f - d*e) (a*c - e^2) y z` | `lean/RiemannSylvester3x3.lean` | `CI #2 ✓` (`38dfaab`) | نواة `Int` |
| 13 | `m3_eq_a_mul_det3` | `(a b c d e f : Int) : (a*b - d^2)*(a*c - e^2) - (a*f - d*e)^2 = a * det3 a b c d e f` | `lean/RiemannSylvester3x3.lean` | `CI #2 ✓` (`38dfaab`) | نواة `Int` |
| 14 | `sylvester_3x3_pos_def` | `(a b c d e f x y z : Int) (ha : a > 0) (hm2 : a*b - d^2 > 0) (hm3 : m3 > 0) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : quad3 a b c d e f x y z > 0` | `lean/RiemannSylvester3x3.lean` | `CI #2 ✓` (`38dfaab`) | `#11` (مضمنة), `#12` |
| 15 | `cramer_2x2_x` | `(p q r s x y : Int) : (p*s - q*r)*x = s*(p*x + q*y) - q*(r*x + s*y)` | `lean/RiemannCongruencePosDef.lean` | `CI #3 ✓` (`3cfe232`) | نواة `Int` |
| 16 | `cramer_2x2_y` | `(p q r s x y : Int) : (p*s - q*r)*y = p*(r*x + s*y) - r*(p*x + q*y)` | `lean/RiemannCongruencePosDef.lean` | `CI #3 ✓` (`3cfe232`) | نواة `Int` |
| 17 | `invertible_2x2_injective_zero` | `(p q r s x y : Int) (hdet : p*s - q*r ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0) : p*x + q*y ≠ 0 ∨ r*x + s*y ≠ 0` | `lean/RiemannCongruencePosDef.lean` | `CI #3 ✓` (`3cfe232`) | `#15`, `#16` |
| 18 | `congruence_preserves_pos_def_2x2` | `(Q : Int → Int → Int) (hQ : ∀ u v, (u ≠ 0 ∨ v ≠ 0) → Q u v > 0) (p q r s x y : Int) (hdet : p*s - q*r ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0) : Q (p*x + q*y) (r*x + s*y) > 0` | `lean/RiemannCongruencePosDef.lean` | `CI #3 ✓` (`3cfe232`) | `#17` |
| 19 | `int_sq_le_sq_of_abs_le` | `(b B : Int) (hlo : -B ≤ b) (hhi : b ≤ B) : b * b ≤ B * B` | `lean/RiemannIntervalSylvester.lean` | `CI #4 ✓` (`ff45b25`) | نواة `Int` |
| 20 | `int_mul_le_mul_of_nonneg` | `(a_lo a c_lo c : Int) (ha0 : a_lo ≥ 0) (hc0 : c_lo ≥ 0) (ha : a_lo ≤ a) (hc : c_lo ≤ c) : a_lo * c_lo ≤ a * c` | `lean/RiemannIntervalSylvester.lean` | `CI #4 ✓` (`ff45b25`) | نواة `Int` |
| 21 | `interval_det2_pos` | `(a_lo a b B c_lo c : Int) ... (hdet_lo : a_lo * c_lo - B * B > 0) : a * c - b * b > 0` | `lean/RiemannIntervalSylvester.lean` | `CI #4 ✓` (`ff45b25`) | `#19`, `#20` |
| 22 | `interval_sylvester_2x2_pos_def` | `(a_lo a b B c_lo c x y : Int) ... (hdet_lo : a_lo * c_lo - B * B > 0) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannIntervalSylvester.lean` | `CI #4 ✓` (`ff45b25`) | `#11` (مضمنة), `#21` |
| 23 | `weil_c53_2x2_det_lower_bound` | `(78839 : Int) * 86698 - 82653 * 82653 = 3665213` | `lean/RiemannWeilC53Cert2x2.lean` | `CI #5 ✓` (`835ce0e`) | نواة `Int` (`omega`) |
| 24 | `weil_c53_2x2_pos_def_certified` | `(a b c x y : Int) (ha : 78839 ≤ a) (hc : 86698 ≤ c) (hblo : -82653 ≤ b) (hbhi : b ≤ 82653) (hne : x ≠ 0 ∨ y ≠ 0) : a*x^2 + 2*b*x*y + c*y^2 > 0` | `lean/RiemannWeilC53Cert2x2.lean` | `CI #5 ✓` (`835ce0e`) | `#22` (مضمنة), `#23` |

## 2. الليّمات المعزولة بانتظار تصريف CI (`R30` — لإطلاق CI `#6`)

ملف مستقل جديد `runs/riemann/lean/RiemannWeilC2003Cert3x3.lean` (شهادة عينية مصدّقة بفترات `mpmath.iv` من `R30` للكتلة العليا $10^{14} \cdot W_{2003, C^1\text{-Leg}}^{(3)} \succ 0$، `333` قوة أولية $<2003$، نواة Lean 4.36.0 الخالصة دون `import` أو Mathlib، `0 sorry`/`0 admit`/`0 native_decide`/`0 bv_decide`، `#print axioms` للجميع؛ بانتظار CI `#6` على `exp/riemann`):

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتمادات |
| :-: | :--- | :--- | :--- | :---: | :--- |
| 25 | `weil_c2003_3x3_m2_lower_bound` | `(7851650 : Int) * 12162806 - 9647959 * 9647959 = 2414982864219` | `lean/RiemannWeilC2003Cert3x3.lean` | `UNCOMPILED_PENDING_CI` | نواة `Int` (`omega`) |
| 26 | `weil_c2003_3x3_m3_lower_bound` | `(2414982864219 : Int) * 24230312801076 - 7649283455760 * 7649283455760 = 4252822701171387922044` | `lean/RiemannWeilC2003Cert3x3.lean` | `UNCOMPILED_PENDING_CI` | نواة `Int` (`omega`) |
| 27 | `weil_c2003_3x3_pos_def_certified` | `(a b c d e f x y z : Int) ... (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : quad3 a b c d e f x y z > 0` | `lean/RiemannWeilC2003Cert3x3.lean` | `UNCOMPILED_PENDING_CI` | `#14` (مضمنة), `#19`, `#20`, `#25`, `#26` |

## 3. العوائق والمسارات المرفوضة (لا تُكرَّر)

- **دقة `float64` / `eigvalsh` لمصفوفات غرام لفايل (`R3`):** تضيع الإشارة تحت ضجيج التقريب؛ يُستخدم `mpmath.eigsy` ومحددات سيلفستر و$LDL^T$ الفترِي بدقة $\ge 45$–$220$ خانة.
- **نافذة جيبية $C^0$ في المجال الترددي (`R5`) وأساسات جيب التمام $C^0$ (`R24`–`R26`):** ذيل أرخميدس البطيء، وتضخّم تكييف كارثي ($10^{17}$–$10^{20}\times$) وثغرات كشف دورية عمياء؛ استُبدلت بتكامل أرخميدس الزمني المتراص على $[0, 2L]$ وبأساس ليجندر الزوجي $C^1$ ($\phi_k(x)=P_{2k}(x/L)(1-(x/L)^2)^2$).
- **تقدير $\hat{c}_d = A_d(T_{\max}^4)$ في معيار القوة الرابعة (`R9`–`R10`):** يفرض $R_d(T_{\max}^4)=0$ قسرًا ويخفض $S_d(T)/T^2$ بـ `26.9%`–`31.4%`؛ يجب فصل الأفق المرجعي $Y_{\text{ref}} \gg T_{\text{eval}}^4$ أو الحساب التحليلي عبر دوال Dirichlet $L$ (`R19`).
- **التخميد الحدّي المفرط $C^3$ ($\cos^4$) عند $c=53$ (`R11`):** يضاعف $\kappa$ بـ `12.6732×` مقارنةً بـ $C^1$ Hann لتضييق الدعم الفعّال.
- **النافذة المستطيلة $C^{-1}$ بلا تخميد عند $c=53$ (`R12`):** تضاعف $\kappa$ بـ `112.316×` مقارنةً بـ $C^1$ Hann لتضخّم $\lambda_{\max}$، وتتطلب مشتقة يمنى غير صفرية $g'_{jk}(0^+)=-(-1)^{j+k}$.
- **النافذة الجيبية $C^0$ ($\cos^1$) عند $c=53$ (`R13`):** تظل أسوأ من $C^1$ Hann بـ `17.6814×` ($\kappa = 9.66607\times 10^{18}$ مقابل `5.4668e+17`)، ما يؤكد أن $C^1$ Hann هو القاع الأمثل على المنحنى الرباعي ($C^{-1} \to C^0 \to C^1 \to C^3$).
- **إعادة التعامُد $L^2([-L,L])$ (Gram–Schmidt / Cholesky) لخفض $\kappa$ عند $N=8$ (`R14` — مُدحَض):** مصفوفة غرام $G$ جيدة التكييف ($\kappa_2(G)=995.47$ عند $N=6$ و`2994.14` عند $N=8$)، وإعادة التعامُد رفعت $\kappa$ إلى `1.20696e+27` (`88.59×` أسوأ)؛ التلاشي الطيفي جوهري لمؤثر فايل المتراص.
- **التكامل الفترِي منخفض الرتبة ($O(\delta)$ ريمان + $O(\delta^2)$ نقطة وسطى) في `mpmath.iv` عند $c=53$ (`R15`):** عرض `0.352`–`3.45` عاجز عن حسم `det_1 ~ 7.88e-7`؛ أُغلق نهائيًا في `R16` بالتكامل التحليلي المغلق بالمتسلسلتين (برنولي + هندسية) وتعمّم في `R29`–`R30` بعزوم أحاديات أرخميدية شاملة خفضت العرض إلى `8.28e-85` وصدّقت $W_{2003, C^1\text{-Leg}}^{(16)} \succ 0$ بالكامل!
- **مقارنة الفترات فائقة الدقة (`10^-35`) مع سلاسل JSON مقربة إلى 6 خانات (`R16`):** فحص الاحتواء الحرفي ضد سلاسل 6 خانات يعطي `False`؛ يجب مقارنة الاحتواء دائمًا ضد حساب مرجعي كامل الدقة (`dps >= 65`).
- **استقراء قانون القوة الرتيب لـ $\kappa(L)$ عبر الأصفار العقدية (`R21`–`R23`):** يفشل عند العبور فوق عقد $\hat{\phi}(\gamma)$؛ يجب اختبار $L$ عند قطع أولي صريح (`c=1009`, `c=2003`).
- **تفاؤل اقتطاع الطيف عند 80 صفرًا أو 150 صفرًا لحساب أفق الكشف (`R28`–`R30`):** أعطى اقتطاع 80 صفرًا نتيجة متفائلة كاذبة لـ `c=1009, N=12` عند $\gamma=100$ (`0.4958`)، كما ضيّق تدقيق 200 صفر ($\gamma_{200}=396.38$) أفق `c=1009, N=16` من `106.25` إلى `100.25` (مع خفض خطأ $\lambda_{\min}$ الطيفي إلى `0.33%`)؛ يُعتمد $\ge 200$ صفرًا مع صيغة الرباعية الصريحة $4(uu^T - vv^T)$ ومعايرة متقاطعة ضد المصفوفة الأولية المصدّقة.
- **توسيع البعد عند قطع صغير (`c=1009, N=18`) بدل توسيع القطع الأولي (`c=2003, N=16`) (`R30`):** عند `c=1009, N=18` يتدهور التكييف إلى `6.73e+41` (**أسوأ بـ `50,113×`** من `c=2003, N=16` عند `1.34e+37`) مع أفق كشف أضعف (`112.75` مقابل `115.50` و`122.50` مقابل `139.25`).
- **دقة `dps=15` لحساب معاملات لي $\lambda_n$ (`R2`) وفحص الشبكة الخشنة لأزواج ليهمر `#6709/#6710` (`R2`):** فشل عددي كارثي؛ يلزم `dps >= 80` لـ $\lambda_n$ وفحص فترِي معتمد (ARB/FLINT) لا مجرد شبكة.
