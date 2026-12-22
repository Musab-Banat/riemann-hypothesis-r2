# سجل الليّمات الموثّقة والعوائق المرفوضة (`runs/riemann/`)

> **بوابة الصدق الحرفية:** «لم أثبت المسألة»
> **النطاق المعزول:** `runs/riemann/` على الفرع `exp/riemann` في مستودع `Musab-Banat/riemann-hypothesis-r2` فقط.
> **بوابة Lean 4.36.0:** `0 sorry`، `0 admit`، `0 native_decide`، `0 bv_decide`، والمسلمات القياسية فقط `{propext, Classical.choice, Quot.sound}`.
> **الاستخدام:** يُراجع هذا السجل **قبل كل جولة** لإعادة البناء فوق الليّمات المصرّفة ومنع تكرار العوائق المرفوضة.

## 1. الليّمات المصرّفة والمؤكدة في CI (`#1`–`#7` — `30` ليّما خضراء)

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
| 25 | `weil_c2003_3x3_m2_lower_bound` | `(7851650 : Int) * 12162806 - 9647959 * 9647959 = 2414982864219` | `lean/RiemannWeilC2003Cert3x3.lean` | `CI #6 ✓` (`4f7650d`) | نواة `Int` (`omega`) |
| 26 | `weil_c2003_3x3_m3_lower_bound` | `(2414982864219 : Int) * 24230312801076 - 7649283455760^2 = 4252822701171387922044` | `lean/RiemannWeilC2003Cert3x3.lean` | `CI #6 ✓` (`4f7650d`) | نواة `Int` (`omega`) |
| 27 | `weil_c2003_3x3_pos_def_certified` | `(a b c d e f x y z : Int) ... (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : quad3 a b c d e f x y z > 0` | `lean/RiemannWeilC2003Cert3x3.lean` | `CI #6 ✓` (`4f7650d`) | `#14` (مضمنة), `#19`, `#20`, `#25`, `#26` |
| 28 | `sq_add4` | `(p q r s : Int) : (p + q + r + s)^2 = p^2 + q^2 + r^2 + s^2 + 2*(p*q) + ... + 2*(r*s)` | `lean/RiemannSylvester4x4.lean` | `CI #7 ✓` (`9b81390`) | نواة `Int` |
| 29 | `schur_4x4_quadratic_identity` | `(a b c g u v w d e f x y z t : Int) : a * quad4 ... = (a*x + u*y + v*z + w*t)^2 + quad3 (Schur_3x3) y z t` | `lean/RiemannSylvester4x4.lean` | `CI #7 ✓` (`9b81390`) | `#28` |
| 30 | `sylvester_4x4_pos_def` | `(a b c g u v w d e f x y z t : Int) (ha : a > 0) (hs1 hs2 hs3 > 0) (hne : x≠0∨y≠0∨z≠0∨t≠0) : quad4 ... > 0` | `lean/RiemannSylvester4x4.lean` | `CI #7 ✓` (`9b81390`) | `#14` (مضمنة), `#29` |

## 2. الليّمات المعزولة بانتظار تصريف CI (`R32` — لإطلاق CI `#8`)

ملف مستقل جديد `runs/riemann/lean/RiemannWeilC4001Cert4x4.lean` (أول شهادة عينية `4×4` مصدّقة بفترات `mpmath.iv` في Lean 4.36.0 للكتلة العليا $10^{17} \cdot W_{4001, C^1\text{-Leg}}^{(4)} \succ 0$، `589` قوة أولية $<4001$، دون `import` أو `sorry` أو `native_decide`، `#print axioms` للجميع؛ بانتظار CI `#8` فور تفرّغ منفذ الرفع الاحتياطي):

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتمادات |
| :-: | :--- | :--- | :--- | :---: | :--- |
| 31 | `weil_c4001_4x4_s11_lower_bound` | `(17002188446 : Int) * 13774931766 - 15297202360^2 = 199585673534006036` | `lean/RiemannWeilC4001Cert4x4.lean` | `UNCOMPILED_PENDING_CI` | نواة `Int` (`omega`) |
| 32 | `weil_c4001_4x4_u11_lower_bound` | `T11_lo * T22_lo - T12_hi^2 = 28842855698385385567866880109436300739268406385334875130863576420` | `lean/RiemannWeilC4001Cert4x4.lean` | `UNCOMPILED_PENDING_CI` | نواة `Int` (`omega`) |
| 33 | `weil_c4001_4x4_pos_def_certified` | `(a b c g u v w d e f x y z t : Int) ... (hne : x≠0∨y≠0∨z≠0∨t≠0) : quad4 ... > 0` | `lean/RiemannWeilC4001Cert4x4.lean` | `UNCOMPILED_PENDING_CI` | `#30` (مضمنة), `#19`, `#20`, `#31`, `#32` |

## 3. العوائق والمسارات المرفوضة (لا تُكرَّر)

- **دقة `float64` / `eigvalsh` لمصفوفات غرام لفايل (`R3`):** تضيع الإشارة تحت ضجيج التقريب؛ يُستخدم `mpmath.eigsy` ومحددات سيلفستر و$LDL^T$ الفترِي بدقة $\ge 45$–$260$ خانة.
- **نافذة جيبية $C^0$ في المجال الترددي (`R5`) وأساسات جيب التمام $C^0$ (`R24`–`R26`):** ذيل أرخميدس البطيء، وتضخّم تكييف كارثي ($10^{17}$–$10^{20}\times$) وثغرات كشف دورية عمياء؛ استُبدلت بتكامل أرخميدس الزمني المتراص على $[0, 2L]$ وبأساس ليجندر الزوجي $C^1$ ($\phi_k(x)=P_{2k}(x/L)(1-(x/L)^2)^2$).
- **تقدير $\hat{c}_d = A_d(T_{\max}^4)$ في معيار القوة الرابعة (`R9`–`R10`):** يفرض $R_d(T_{\max}^4)=0$ قسرًا ويخفض $S_d(T)/T^2$ بـ `26.9%`–`31.4%`؛ يجب فصل الأفق المرجعي $Y_{\text{ref}} \gg T_{\text{eval}}^4$ أو الحساب التحليلي عبر دوال Dirichlet $L$ (`R19`).
- **التخميد الحدّي المفرط $C^3$ ($\cos^4$) عند $c=53$ (`R11`):** يضاعف $\kappa$ بـ `12.6732×` مقارنةً بـ $C^1$ Hann لتضييق الدعم الفعّال.
- **النافذة المستطيلة $C^{-1}$ بلا تخميد عند $c=53$ (`R12`):** تضاعف $\kappa$ بـ `112.316×` مقارنةً بـ $C^1$ Hann لتضخّم $\lambda_{\max}$، وتتطلب مشتقة يمنى غير صفرية $g'_{jk}(0^+)=-(-1)^{j+k}$.
- **النافذة الجيبية $C^0$ ($\cos^1$) عند $c=53$ (`R13`):** تظل أسوأ من $C^1$ Hann بـ `17.6814×` ($\kappa = 9.66607\times 10^{18}$ مقابل `5.4668e+17`)، ما يؤكد أن $C^1$ Hann هو القاع الأمثل على المنحنى الرباعي ($C^{-1} \to C^0 \to C^1 \to C^3$).
- **إعادة التعامُد $L^2([-L,L])$ (Gram–Schmidt / Cholesky) لخفض $\kappa$ عند $N=8$ (`R14` — مُدحَض):** مصفوفة غرام $G$ جيدة التكييف ($\kappa_2(G)=995.47$ عند $N=6$ و`2994.14` عند $N=8$)، وإعادة التعامُد رفعت $\kappa$ إلى `1.20696e+27` (`88.59×` أسوأ)؛ التلاشي الطيفي جوهري لمؤثر فايل المتراص.
- **التكامل الفترِي منخفض الرتبة ($O(\delta)$ ريمان + $O(\delta^2)$ نقطة وسطى) في `mpmath.iv` عند $c=53$ (`R15`):** عرض `0.352`–`3.45` عاجز عن حسم `det_1 ~ 7.88e-7`؛ أُغلق نهائيًا في `R16` وتعمّم في `R29`–`R32` بعزوم أحاديات أرخميدية شاملة خفضت العرض إلى `3.56e-102` وصدّقت $W_{8009, C^1\text{-Leg}}^{(16)} \succ 0$ (`1,056` قوة أولية) بالكامل!
- **مقارنة الفترات فائقة الدقة (`10^-35`) مع سلاسل JSON مقربة إلى 6 خانات (`R16`):** فحص الاحتواء الحرفي ضد سلاسل 6 خانات يعطي `False`؛ يجب مقارنة الاحتواء دائمًا ضد حساب مرجعي كامل الدقة (`dps >= 65`).
- **استقراء قانون القوة الرتيب لـ $\kappa(L)$ عبر الأصفار العقدية (`R21`–`R23`):** يفشل عند العبور فوق عقد $\hat{\phi}(\gamma)$؛ يجب اختبار $L$ عند قطع أولي صريح (`c=1009`, `c=2003`, `c=4001`, `c=8009`).
- **تفاؤل اقتطاع الطيف عند 80–150 صفرًا وتوقّع نمو خطي لـ $\gamma_{\text{first}}$ بثبات $N=16$ (`R28`–`R32`):** عند `c=8009, N=16` (`M=250` صفرًا، `0.0` انزياح مقابل `M=200`) قفز $\gamma_{\text{last}}$ إلى `195.75` وهبط $\delta_{\text{crit}}(100)$ إلى `0.3225 < 0.35`، لكن $\gamma_{\text{first}}$ لم يتجاوز `151.75` (دون هدف `165`) بسبب ثغرة عقدية دورية قرب `152.0` ($\pi/L \approx 0.699$) عند ثبات `N=16`؛ لكسر $\gamma_{\text{first}} > 165$ عند `c=8009` يلزم رفع البعد إلى `N=18`.
- **دقة `dps=15` لحساب معاملات لي $\lambda_n$ (`R2`) وفحص الشبكة الخشنة لأزواج ليهمر `#6709/#6710` (`R2`):** فشل عددي كارثي؛ يلزم `dps >= 80` لـ $\lambda_n$ وفحص فترِي معتمد (ARB/FLINT) لا مجرد شبكة.
