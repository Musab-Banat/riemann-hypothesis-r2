# سجل التعريفات والافتراضات واللمم — فرضية ريمان (`runs/riemann/`)

**بوابة البرهان:** لم أثبت المسألة.

## 1. التعريفات والاتفاقيات ومجال كل عبارة

1. **متسلسلة ديريكليه لدالة زيتا لريمان:**
   $$\zeta(s) := \sum_{n=1}^{\infty} n^{-s}, \qquad s = \sigma + it \in \mathbb{C}, \quad \sigma = \Re(s) > 1.$$
   - **المجال والتقارب:** تتقارب المتسلسلة مطلقًا لكل $\Re(s) > 1$، ومنتظمًا على كل مجموعة متراصة داخل $\{s \in \mathbb{C} : \Re(s) > 1\}$، فتُعرّف دالة تحليلية (هولومورفية) هناك.
   - **جداء أويلر (Euler Product):**
     $$\zeta(s) = \prod_{p \text{ prime}} (1 - p^{-s})^{-1}, \qquad \Re(s) > 1,$$
     ومنه يُستنتج مباشرة أن $\zeta(s) \neq 0$ لكل $\Re(s) > 1$.

2. **الامتداد التحليلي الأولي إلى $\Re(s) > 0$ (باستثناء $s = 1$):**
   عبر دالة إيتا لديريكليه:
   $$\eta(s) := \sum_{n=1}^{\infty} (-1)^{n-1} n^{-s} = (1 - 2^{1-s})\zeta(s), \qquad \Re(s) > 0.$$
   تتقارب $\eta(s)$ لكل $\Re(s) > 0$، فتمتد $\zeta(s)$ تحليليًا إلى $\{s : \Re(s) > 0\} \setminus \{1\}$ (بعد التحقق من إزالة الأقطاب الظاهرية عند $s = 1 + \frac{2\pi i k}{\ln 2}, k \neq 0$ باستخدام معادلة شبيهة بالأساس $3$ أو صيغة أويلر–ماكلورين).

3. **الامتداد الميرومورفي الكامل إلى $\mathbb{C} \setminus \{1\}$ والدالة المكتملة $\xi(s)$:**
   تُعرّف الدالة المكتملة:
   $$\xi(s) := \frac{1}{2} s(s-1)\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s).$$
   باستخدام صيغة تحويل ميلين لدالة ثيتا لجاكوبي $\psi(x) = \sum_{n=1}^{\infty} e^{-\pi n^2 x}$، تكتب $\xi(s)$ بالتكامل الصالح لجميع $s \in \mathbb{C}$:
   $$\xi(s) = \frac{1}{2} - \frac{s(1-s)}{2} \int_{1}^{\infty} \psi(x)\left(x^{s/2} + x^{(1-s)/2}\right)\frac{dx}{x} \quad (\text{أو بصيغة ريمان المكافئة}).$$
   - **النتيجة:** $\xi(s)$ دالة صحيحة (entire) من الرتبة $1$ على $\mathbb{C}$ كاملًا، وتحقق المعادلة الدالية:
     $$\xi(s) = \xi(1-s) \qquad \forall s \in \mathbb{C}.$$
   - وبذلك تمتد $\zeta(s)$ كدالة ميرومورفية على $\mathbb{C}$ بقطب وحيد بسيط عند $s = 1$ وباقي $\operatorname{Res}_{s=1}\zeta(s) = 1$.

4. **الأصفار التافهة وغير التافهة:**
   - **الأصفار التافهة:** $s = -2k$ لكل $k \in \mathbb{Z}_{\ge 1}$ (تنشأ لإلغاء الأقطاب البسيطة لدالة $\Gamma(s/2)$ عند الأعداد الصحيحة الزوجية السالبة، بينما يُلغي العامل $s$ القطب عند $s=0$ ويكون $\zeta(0) = -\frac{1}{2} \neq 0$).
   - **الأصفار غير التافهة:** جميع الأصفار $\rho = \beta + i\gamma$ للدالة $\zeta(s)$ في الشريط الحرج $0 < \Re(\rho) < 1$ (مع استبعاد المستقيمين $\Re(s)=1$ و$\Re(s)=0$ بمبرهنة هادامار ودي لا فاليه بوسان 1896)، وهي تطابق تمامًا أصفار $\xi(s)$، وتأتي متناظرة تحت $\rho \mapsto \bar{\rho}$ و$\rho \mapsto 1-\rho$.

5. **فرضية ريمان (RH):**
   $$\forall \rho \in \mathbb{C},\quad \xi(\rho) = 0 \implies \Re(\rho) = \frac{1}{2}.$$

---

## 2. اللمم المصوغة بدقة (مثبتة مقابل تخمينية)

### Lemma 1 (مثبتة رياضيًا — تأخر الكشف الكمي في معيار لي)
- **الفرضيات:** افترض وجود صفر غير تافه $\rho_0 = (\frac{1}{2} + \delta) + i\gamma_0$ للدالة $\zeta(s)$ بحيث $\delta \in (0, \frac{1}{2})$ و$\gamma_0 > 0$، مع رباعيته المتناظرة $Q(\rho_0) = \{\rho_0, \bar{\rho}_0, 1-\rho_0, 1-\bar{\rho}_0\}$.
- **المنطوق:** معامل التضخيم الأسي لمساهمة الصفر $1-\rho_0$ في معامل لي $\lambda_n = \sum_{\rho}^* \left[1 - (1 - 1/\rho)^n\right]$ هو بالضبط:
  $$r(\rho_0) := \left|1 - \frac{1}{1-\rho_0}\right| = \sqrt{1 + \frac{2\delta}{(1/2 - \delta)^2 + \gamma_0^2}} > 1.$$
  وعليه، فإن لوغاريتم التضخيم يحقق:
  $$\ln r(\rho_0) = \frac{1}{2}\ln\!\left(1 + \frac{2\delta}{(1/2 - \delta)^2 + \gamma_0^2}\right) \le \frac{\delta}{(1/2 - \delta)^2 + \gamma_0^2}.$$
  وبالتالي فإن أصغر رتبة $n$ تلزم لتضاعف سعة التذبذب ($r(\rho_0)^n \ge 2$) تحقق الحد الأدنى الصارم:
  $$n \ge \frac{\ln 2}{\delta}\left(\left(\frac{1}{2} - \delta\right)^2 + \gamma_0^2\right).$$
- **الحالة:** **مثبتة رياضيًا (Proved)** — برهان جبري مركّب مباشر من متطابقة $|1 - 1/w|^2 = 1 + \frac{1 - 2\Re(w)}{|w|^2}$ مع $w = 1 - \rho_0$ و$\Re(w) = \frac{1}{2} - \delta$، بالإضافة إلى المتباينة $\ln(1+x) \le x$ لكل $x > 0$.

### Lemma 2 (مثبتة رياضيًا — شهادة تغيّر الإشارة لدالة هاردي $Z(t)$ وحد الإخفاق الشبكي)
- **الفرضيات:** لتكن $Z(t) = e^{i\theta(t)}\zeta(\frac{1}{2} + it)$ دالة هاردي الحقيقية التحليلية على $(0, \infty)$، وليكن $[a, b] \subset (0, \infty)$ مجالًا متراصًا.
- **المنطوق:**
  1. إذا تحقق وجود تقديرين عدديين $\tilde{Z}(a), \tilde{Z}(b)$ بحدي خطأ مطلقين $\varepsilon_a < |\tilde{Z}(a)|$ و$\varepsilon_b < |\tilde{Z}(b)|$ وكان $\tilde{Z}(a)\tilde{Z}(b) < 0$، فبمبرهنة القيمة الوسطى يوجد $t^* \in (a, b)$ يحقق $\zeta(\frac{1}{2}+it^*) = 0$.
  2. بالمقابل، إذا كان $\sup_{t \in [a,b]} |Z''(t)| \le M_2$ وكانت المسافة بين صفرين متتاليين داخل فترة شبكة طولها $h$ هي $\Delta\gamma < h$، فإن أقصى ارتفاع ممكن لدالة $Z(t)$ بين الصفرين لا يتجاوز $\frac{1}{8} M_2 (\Delta\gamma)^2 \le \frac{1}{8} M_2 h^2$؛ وعندما يقع الصفران بين عقدتين متجاورتين للشبكة، يفشل فحص تغيّر الإشارة الشبكي تمامًا في كشف كليهما.
- **الحالة:** **مثبتة رياضيًا (Proved)** — برهان تحليلي أولي (مبرهنة القيمة الوسطى + باقي تايلور/خطأ الاستيفاء الخطي).

### Lemma 3 (تخمينية / غير مثبتة — الإيجابية المنتظمة لمصفوفات غرام لفايل–لاغور)
- **الفرضيات:** لتكن $G^{(N)}_{jk} = W(\phi_j * \widetilde{\phi}_k)$ لمجموعة دوال أساس لاغور $\phi_k(u) = e^{-u/2}L_k(u)$ تحت توزيعة فايل $W$.
- **المنطوق:** $\lambda_{\min}(G^{(N)}) \ge 0$ لكل $N \ge 1$.
- **الحالة:** **تخمينية / غير مثبتة (Conjectural)** — مكافئة لفرضية ريمان (عبر معيار إيجابية فايل وبومبييري–لاغارياس 1999). فحص $G^{(N)} \succeq 0$ لأي $N$ منتهٍ لا يثبت الإيجابية عند $N \to \infty$.

---

## 3. المصادر والمراجع الأساسية

- Riemann, B. (1859). *Über die Anzahl der Primzahlen unter einer gegebenen Grösse*.
- Hadamard, J. (1896) & de la Vallée Poussin, C.-J. (1896). Non-vanishing of $\zeta(1+it)$ and Prime Number Theorem.
- Robin, G. (1984). *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*, J. Math. Pures Appl. 63, 187–213.
- Li, X.-J. (1997). *The positivity of a sequence of numbers and the Riemann hypothesis*, J. Number Theory 65, 325–333.
- Bombieri, E., & Lagarias, J. C. (1999). *Complements to Li's criterion for the Riemann hypothesis*, J. Number Theory 77, 274–287.
- Lagarias, J. C. (2002). *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math. Monthly 109(6), 534–543.
- Platt, D., & Trudgian, T. (2021). *The Riemann hypothesis is true up to $3 \cdot 10^{12}$*, Bull. Lond. Math. Soc. 53(3), 792–797.
- Odlyzko, A. M., & te Riele, H. J. J. (1985). *Disproof of the Mertens conjecture*, J. Reine Angew. Math. 357, 138–160.
