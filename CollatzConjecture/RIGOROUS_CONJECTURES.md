# コラッツ予想に関する厳密予想体系
## 普遍エントロピー定数 $\Lambda_{\mathrm{Col}}$ によるサイクル剛性・3-進フーリエ減衰・各点シラキュース漂流の統一

> [!NOTE]
> 本書はコラッツ予想（$3n+1$ 問題）の「証明」を主張するものではない。最新の一次研究（2022–2026）の上に立ち、**反証可能で定量的かつ証明戦略へ直結する 3 つの厳密予想（予想 I・II・III）**を定式化し、無条件に成立する基盤・新規定理と論理的含意関係を **Lean 4 機械検証**および**高精度数値実験**によって確立する研究文書である。

---

## 第 1 章：基本定義と 2026 年時点の研究到達点

### 1.1 写像と不変量の厳密定義

正整数集合を $\mathbb{N}_+ = \{1, 2, 3, \dots\}$、正の奇数集合を $\mathbb{O}_+ = 2\mathbb{N} + 1 = \{1, 3, 5, \dots\}$ とする。

1. **標準コラッツ写像** $\operatorname{Col} : \mathbb{N}_+ \to \mathbb{N}_+$：
   $$\operatorname{Col}(n) := \begin{cases} n/2 & (n \equiv 0 \pmod 2), \\ 3n + 1 & (n \equiv 1 \pmod 2). \end{cases}$$
2. **圧縮コラッツ写像** $T : \mathbb{N}_+ \to \mathbb{N}_+$：
   $$T(n) := \begin{cases} n/2 & (n \equiv 0 \pmod 2), \\ (3n + 1)/2 & (n \equiv 1 \pmod 2). \end{cases}$$
3. **シラキュース写像** $\operatorname{Syr} : \mathbb{O}_+ \to \mathbb{O}_+$：
   $$\operatorname{Syr}(n) := \frac{3n + 1}{2^{a(n)}}, \qquad a(n) := v_2(3n + 1) \ge 1.$$
   奇数 $n_0 \in \mathbb{O}_+$ に対し $n_k := \operatorname{Syr}^k(n_0)$、$a_k := a(n_k) = v_2(3n_k + 1)$ とし、
   - **$K$-ステップ付値列（トレース）**：$\mathbf{a}_K(n_0) := (a_0, a_1, \dots, a_{K-1}) \in \mathbb{N}_+^K$
   - **累積 2-進付値和**：$A_K(n_0) := \sum_{j=0}^{K-1} a_j$
   - **Böhm–Sontacchi 重み**：任意の $\mathbf{a} = (a_0, \dots, a_{K-1}) \in \mathbb{N}_+^K$ に対し
     $$W(\mathbf{a}) := \sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j}, \qquad A_j := \sum_{i=0}^{j-1} a_i \quad (A_0 = 0).$$
   - **シラキュース初回停止時間**：$\sigma_{\mathrm{Syr}}(n_0) := \inf\{K \ge 1 : \operatorname{Syr}^K(n_0) < n_0\}$
   - **シラキュース総停止時間**：$K_\infty(n_0) := \inf\{K \ge 0 : \operatorname{Syr}^K(n_0) = 1\}$

### 1.2 2026 年時点における既知の厳密ベンチマーク（一次文献確認済み）

| 分野 | 主要結果 | 出典 |
|---|---|---|
| **網羅的計算検証** | すべての $n < 2^{71} \approx 2.36118 \times 10^{21}$ が $\{1,4,2\}$ へ収束 | David Bařina (*J. Supercomputing*, 2025, DOI `10.1007/s11227-025-07337-0`) |
| **非自明サイクル下界** | 局所最小個数 $m \ge 92$；$n \le 3\cdot 2^{69}$ 検証との結合により奇数元個数 $K \ge 137{,}528{,}045{,}312 \approx 1.375 \times 10^{11}$（総ステップ $S \ge 217{,}976{,}794{,}617$） | Christian Hercher (*J. Integer Seq.*, 2023) ＋ Bařina (2025) ＋ 本研究 `exp1` 連分数検算 |
| **ほとんどすべての軌道** | 任意の $f(N) \to \infty$ に対し、**対数密度 1** のほとんどすべての $N$ で $\operatorname{Col}_{\min}(N) < f(N)$ | Terence Tao (*Forum Math. Pi*, 2022, Theorem 1.3) |
| **3-進フーリエ減衰** | 任意の $A > 0$ と $3 \nmid \xi$ で $|\mathbb{E}[e(-\xi\,\mathbf{Syrac}(\mathbb{Z}/3^n\mathbb{Z})/3^n)]| \ll_A n^{-A}$（超多項式減衰；Remark 1.15 で指数減衰 $O(e^{-cn})$ の可能性を指摘） | Terence Tao (*Forum Math. Pi*, 2022, Prop. 1.14 & 1.17) |
| **到達整数個数下界** | $1$ に到達する $x$ 以下の整数個数 $\pi_1(x) \ge c\,x^{0.84}$ | Krasikov & Lagarias (*Acta Arith.*, 2003) |
| **大偏差・確率モデル** | 圧縮総停止時間の臨界定数 $\gamma_{\mathrm{BP}} = (\ln 2 - r_H \ln 3)^{-1} \approx 41.6776476557$、最大逸脱 $\limsup \frac{\ln M(n)}{\ln n} = 2$ | Lagarias & Weiss (*Ann. Appl. Probab.*, 1992) |
| **2-進共役構造** | $\mathbb{Z}_2$ 上の共役同相 $\Phi$（$S \circ \Phi = \Phi \circ T$）と周期性予想 $\Phi(\mathbb{Q}\cap\mathbb{Z}_2) = \mathbb{Q}\cap\mathbb{Z}_2$ | Bernstein & Lagarias (*Canad. J. Math.*, 1996) |
| **1-ビット構造帰着** | Map Balance Theorem（深さ $K \ge 5$ で写像側偏りは誤差 1）；コラッツ予想を $n \equiv 1 \pmod 8$ の **bit-4（$\bmod 32$）軌道混合**へ帰着 | Edward Y. Chang (`arXiv:2603.11066`, `arXiv:2603.25753`, 2026) |
| **メタ数学的障壁** | 一般化コラッツ問題の全入力停止判定は $\Pi_2^0$-完全（決定不能） | Conway (1972); Kurtz & Simon (TAMC 2007) |

---

## 第 2 章：普遍コラッツ・エントロピー定数 $\Lambda_{\mathrm{Col}}$

シラキュース 1 ステップの 2-進付値 $a \sim \mathrm{Geom}(1/2)$（$\mathbb{P}(a = k) = 2^{-k}$, $k \ge 1$）の積率母関数は $\mathbb{E}[e^{ta}] = \frac{e^t}{2 - e^t}$（$t < \ln 2$）である。その Legendre–Fenchel 変換（Cramér 大偏差レート関数）は、$\alpha > 1$ に対して次で与えられる：

$$J(\alpha) := \sup_{t < \ln 2} \left(t \alpha - \ln \frac{e^t}{2 - e^t}\right) = \alpha \ln 2 + (\alpha - 1)\ln(\alpha - 1) - \alpha \ln \alpha.$$

臨界バランス点 $\alpha = \log_2 3 = \frac{\ln 3}{\ln 2} \approx 1.584962500721156\dots$ における値を**普遍コラッツ・エントロピー定数**と定義する：

$$\Lambda_{\mathrm{Col}} := J(\log_2 3) = \ln 3 + (\log_2 3 - 1)\ln(\log_2 3 - 1) - (\log_2 3)\ln(\log_2 3) = 0.05497947281081707167\dots$$

関連する厳密定数（`exp1_cycle_rigidity.py` / `exp3_syracuse_drift_and_mixing.py` による 80 桁精度計算）：

| 定数 | 厳密表式 | 数値（小数 15 桁） |
|---|---|---|
| $\log_2 3$ | $\ln 3 / \ln 2$ | `1.584962500721156` |
| $\Lambda_{\mathrm{Col}}$ | $J(\log_2 3)$ | `0.054979472810817` |
| $e^{-\Lambda_{\mathrm{Col}}}$ | $\dfrac{(\log_2 3)^{\log_2 3}}{3(\log_2 3 - 1)^{\log_2 3 - 1}}$ | `0.946504576832584` |
| $C_{\mathrm{Syr,stop}}^*$ | $1 / \Lambda_{\mathrm{Col}}$ | `18.188606563052612` |
| $C_{\mathrm{comp,stop}}^*$ | $\log_2 3 / \Lambda_{\mathrm{Col}} = 1 / I(\ln 2 / \ln 3)$ | `28.828259342809101` |
| $r_H$ | $I(r_H) = \ln 2 - r_H \ln 3$ の解 | `0.609089767923819` |
| $\gamma_{\mathrm{BP}}$ | $(\ln 2 - r_H \ln 3)^{-1}$ | `41.677647655654403` |
| $\gamma_{\mathrm{Syr},\infty}^*$ | $r_H \cdot \gamma_{\mathrm{BP}}$ | `25.385428738193226` |

### なぜ $\Lambda_{\mathrm{Col}}$ が 3 戦線を同時に支配するのか

1. **サイクル空間（予想 I）**：長さ $K$・総付値 $S = \lceil K \log_2 3 \rceil$ の正整数組成の総数 $\binom{S-1}{K-1}$ は漸近的に $\exp\big((\ln 3 - \Lambda_{\mathrm{Col}})K + o(K)\big) \approx (2.8395)^K$ であり、分母スケール $D \approx 3^K$ に対する比が $\exp(-\Lambda_{\mathrm{Col}} K)$ で指数消滅する。
2. **Tao の 3-進フーリエ空間（予想 II）**：周波数 $\xi = 2^k$（$k = \lfloor n\log_2 3 - \delta_0 \rfloor$）では、事象 $\{S_n \le k\}$ において $2^k X_n \pmod{3^n}$ の 3-進剰余折り返しが解除され、確率 $\mathbb{P}(S_n \le k) \asymp n^{-1/2} e^{-\Lambda_{\mathrm{Col}} n}$ が高周波フーリエ振幅の主コヒーレント成分を供給する。
3. **シラキュース初回停止時間（予想 III）**：$K$ ステップの間 $n_K \ge n_0$ を維持するためには平均 2-進付値 $\bar{a}_K \le \log_2 3 + O(1/n_0)$ が必要であり、ランダムモデルでの生存確率は $e^{-\Lambda_{\mathrm{Col}} K}$。よって $N$ 以下の奇数群の最長初回停止時間は $\ln N / \Lambda_{\mathrm{Col}} \approx 18.1886 \ln N$ で支配される。

---

## 第 3 章：無条件に証明された基盤定理および新規解析定理

以下の定理 1・定理 2（および予想 I・III の論理的含意定理）は、すべて外部依存ゼロの純粋 Lean 4（`lean/CollatzRigorous/`）で `sorry` ゼロ機械検証済みである。

### 定理 1（シラキュース基本恒等式・Böhm–Sontacchi サイクル方程式・巡回 GCD 不変性）［Lean 4 機械証明済み］
- **(1a) 基本線形恒等式**（`syrIter_fundamental_eq`）：すべての $k \in \mathbb{N}$ と $n \in \mathbb{N}$ に対し
  $$2^{A_k(n)} \operatorname{Syr}^k(n) = 3^k n + W(\mathbf{a}_k(n)).$$
- **(1b) サイクル方程式**（`bohm_sontacchi_cycle_eq`）：$n \ge 1, K \ge 1$ が $\operatorname{Syr}^K(n) = n$ を満たせば、$3^K < 2^{A_K(n)}$ かつ
  $$n \cdot \big(2^{A_K(n)} - 3^K\big) = W(\mathbf{a}_K(n)).$$
- **(1c) 巡回シフト恒等式と GCD 不変性**（`cycleWeight_rotate_eq`, `gcd_cycleWeight_rotate_eq`）：任意の $a \ge 1$ とリスト $\mathbf{r}$ に対し、$S = a + \sum \mathbf{r}$, $K = 1 + |\mathbf{r}|$, $2^S > 3^K$, $D = 2^S - 3^K$ とおくと、
  $$2^a W(\mathbf{r} \mathbin{+\!+} [a]) = 3 W(a :: \mathbf{r}) + D, \qquad \gcd\big(D,\, W(\mathbf{r} \mathbin{+\!+} [a])\big) = \gcd\big(D,\, W(a :: \mathbf{r})\big).$$
- **(1d) 最小周期の原始性・非定数性**（`minimal_period_trace_primitive`, `nontrivial_cycle_trace_not_const`）：奇数 $n > 1$ の最小正周期 $K_0 \ge 1$ に対するトレース $\mathbf{a}_{K_0}(n)$ は必ず**原始的（真の繰り返しでない）かつ非定数**である。

### 定理 2（純粋自然数漂流降下基準と有限停止時間帰着）［Lean 4 機械証明済み］
- **(2a) 無降下上界**（`syrIter_upper_bound_no_drop`）：すべての $0 \le j < K$ で $\operatorname{Syr}^j(n) \ge n$ ならば
  $$2^{A_K(n)} \cdot \operatorname{Syr}^K(n) \cdot n^K \le n \cdot (3n + 1)^K.$$
- **(2b) 漂流閾値降下基準**（`drift_threshold_implies_drop`）：$n \ge 1, K \ge 1$ が
  $$2^{A_K(n)} \cdot n^K > (3n + 1)^K$$
  を満たせば、必ずある $1 \le j \le K$ で $\operatorname{Syr}^j(n) < n$ となる。
- **(2c) 完全コラッツ予想への帰着**（`conjecture_III_implies_collatz`）：すべての奇数 $n \ge 3$ に対して (2b) を満たす $K \ge 1$ が存在すれば、すべての正整数 $m \ge 1$ に対してある $t \ge 0$ で $\operatorname{Col}^t(m) = 1$ となる。

### 定理 3（2-進乗法座標における Tao フーリエ係数の厳密 IIR 漸化式とプランシュレル・シェル恒等式）［本研究の新規解析定理］
Tao (2022) のシラキュース確率変数 $X_n := \mathbf{Syrac}(\mathbb{Z}/3^n\mathbb{Z}) = \sum_{m=1}^{n} 3^{m-1} 2^{-(a_1 + \dots + a_m)} \pmod{3^n}$（$a_i \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$）に対し、2 は乗法群 $(\mathbb{Z}/3^n\mathbb{Z})^\times$ の原始根（位数 $L_n = \phi(3^n) = 2\cdot 3^{n-1}$）である。高周波フーリエ係数を $F_n(u) := \widehat{\mu_n}(2^u \bmod 3^n) = \mathbb{E}[e(-2^u X_n / 3^n)]$（$u \in \mathbb{Z}/L_n\mathbb{Z}$）とおく。このとき：

1. **厳密 1 次周期 IIR 漸化式**：すべての $n \ge 1$ と $u \in \mathbb{Z}/L_n\mathbb{Z}$ に対し、
   $$F_n(u + 1) = \frac{1}{2} F_n(u) + \frac{1}{2} g_n(u), \qquad g_n(u) := e\!\left(-\frac{2^u \bmod 3^n}{3^n}\right) F_{n-1}(u \bmod L_{n-1})$$
   （ただし $F_0(0) := 1$, $L_0 := 1$）。
2. **厳密プランシュレル・シェル恒等式**：第 $n$ 層の全高周波 $L^2$ エネルギー $\operatorname{Shell}(n) := \sum_{3 \nmid \xi} |\widehat{\mu_n}(\xi)|^2 = \sum_{u=0}^{L_n - 1} |F_n(u)|^2$ は、すべての $n \ge 2$ に対して次を満たす：
   $$\operatorname{Shell}(n) = \operatorname{Shell}(n - 1) + \frac{2}{3} \sum_{u=0}^{L_n - 1} \operatorname{Re}\!\big(F_n(u)\,\overline{g_n(u)}\big).$$

**証明の概略**：
(1) $X_n \equiv 2^{-a_1}(1 + 3 X_{n-1}) \pmod{3^n}$ と $a_1$ の独立性より
$$F_n(u) = \sum_{a=1}^{\infty} 2^{-a} e\!\left(-\frac{2^{u-a} \bmod 3^n}{3^n}\right) F_{n-1}(u - a \bmod L_{n-1}) = \sum_{a=1}^{\infty} 2^{-a} g_n(u - a).$$
$u$ を $u+1$ に移し $a=1$ の項を分離すれば、
$$F_n(u+1) = \frac{1}{2} g_n(u) + \sum_{a=2}^{\infty} 2^{-a} g_n(u + 1 - a) = \frac{1}{2} g_n(u) + \frac{1}{2} F_n(u).$$
(2) $|F_n(u+1)|^2 = \frac{1}{4}|F_n(u)|^2 + \frac{1}{4}|g_n(u)|^2 + \frac{1}{2}\operatorname{Re}(F_n(u)\overline{g_n(u)})$ を $u = 0, \dots, L_n - 1$ で総和する。周期性より $\sum |F_n(u+1)|^2 = \sum |F_n(u)|^2 = \operatorname{Shell}(n)$、また $|g_n(u)| = |F_{n-1}(u \bmod L_{n-1})|$ かつ $L_n = 3 L_{n-1}$ より $\sum_{u=0}^{L_n-1} |g_n(u)|^2 = 3 \operatorname{Shell}(n-1)$。したがって
$$\frac{3}{4} \operatorname{Shell}(n) = \frac{3}{4} \operatorname{Shell}(n-1) + \frac{1}{2} \sum_{u=0}^{L_n-1} \operatorname{Re}\!\big(F_n(u)\overline{g_n(u)}\big)$$
となり、両辺に $4/3$ を掛けて主張を得る。$\square$

> [!TIP]
> 定理 3(1) により、従来 $O(9^n)$〜$O(3^n \log 3^n)$ を要した全高周波スペクトル計算が **$O(3^n)$ 線形時間**へ、さらに極値周波数近傍 $u \in [-W, K]$ の伝播は **$O(n^2)$ 時間**へ劇的に削減された（`exp2` において $n \le 4$ の厳密 PMF DFT と最大誤差 $3.6 \times 10^{-16}$ で完全一致を確認済み）。

---

## 第 4 章：厳密予想 I（算術的サイクル分母剛性予想）

任意の正整数列 $\mathbf{a} = (a_0, \dots, a_{K-1}) \in \mathbb{N}_+^K$（$S = \sum a_j$, $2^S > 3^K$）に対し、$D(S, K) := 2^S - 3^K$ および有理サイクル $q(\mathbf{a}) = W(\mathbf{a})/D(S, K)$ の**既約分母**を
$$Q(\mathbf{a}) := \frac{D(S, K)}{\gcd\big(D(S, K),\, W(\mathbf{a})\big)}$$
と定義する（定理 1(1c) より $Q(\mathbf{a})$ は巡回シフト不変量である）。

### 4.1 実験で判明した代数的落とし穴（円分因子）
`exp1_cycle_rigidity.py` による臨界線 $S = \lceil K \log_2 3 \rceil$（$K = 2 \dots 13$、計 $18{,}778$ 個の原始非定数有理サイクル）の全探索により、次が明らかになった：

| $K$ | $S$ | $D = 2^S - 3^K$ | 原始軌道数 | $\gcd > 1$ 軌道数 | $\max \gcd$ | $\min Q(\mathbf{a})$ | $\dfrac{\ln \min Q}{\ln D}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 7 | 1 | 0 | 1 | 7 | `1.00000` |
| 3 | 5 | 5 | 2 | 0 | 1 | 5 | `1.00000` |
| 4 | 7 | 47 | 5 | 0 | 1 | 47 | `1.00000` |
| 5 | 8 | 13 | 7 | 0 | 1 | 13 | `1.00000` |
| 6 | 10 | $295 = 5 \cdot 59$ | 20 | 6 | 5 | 59 | `0.71700` |
| 7 | 12 | $1909 = 23 \cdot 83$ | 66 | 2 | 23 | 83 | `0.58494` |
| 8 | 13 | $1631 = 7 \cdot 233$ | 99 | 15 | 7 | 233 | `0.73693` |
| 9 | 15 | $13085 = 5 \cdot 2617$ | 333 | 56 | 5 | 2617 | `0.83021` |
| 10 | 16 | $6487 = 13 \cdot 499$ | 497 | 41 | 13 | 499 | `0.70778` |
| 11 | 18 | $84997 = 11 \cdot 7727$ | 1768 | 162 | 11 | 7727 | `0.78874` |
| 12 | 20 | $517135 = 295 \cdot 1753$ | 6288 | 1418 | **1753** | **295** | **`0.43227`** |
| 13 | 21 | $502829$（素数） | 9690 | 0 | 1 | 502829 | `1.00000` |

**重要観察**：$K = 12, S = 20$ では $\gcd(S, K) = 4 > 1$ のため $D = (2^{10} - 3^6)(2^{10} + 3^6) = 295 \times 1753$ と因数分解し、プラス側因子 $2^{10} + 3^6 = 1753 > \sqrt{D}$ が原始列 $\mathbf{a}$ の $W(\mathbf{a})$ を割り切る現象が起きた。したがって、**一般の $(S, K)$ に対して「$Q(\mathbf{a}) \ge \sqrt{D}$」のような安易な予想は $K=12, S=20$ で即座に反証される**。しかし互いに素な $(S, K)$ では最小比が常に $0.5849$ 以上、かつすべての $(S, K)$ で残余分母 $Q(\mathbf{a}) \ge 5$ が保たれている。

### 4.2 厳密予想 I の定式化

> [!IMPORTANT]
> **厳密予想 I（算術的サイクル分母剛性予想 / Arithmetic Cycle Denominator Rigidity Conjecture）**
>
> 任意の原始的かつ非定数な正整数列 $\mathbf{a} = (a_0, \dots, a_{K-1}) \in \mathbb{N}_+^K$（$K \ge 2$, $S = \sum_{j=0}^{K-1} a_j$, $2^S > 3^K$）に対し：
>
> - **(I-a) 基本剛性予想**：既約分母は常に $Q(\mathbf{a}) \ge 5$ を満たす（等号 $Q(\mathbf{a}) = 5$ は $(K, S) = (3, 5)$ のみ）。
> - **(I-b) 互いに素な $(S, K)$ に対するべき的分母剛性予想**：$\gcd(S, K) = 1$ かつ Hercher 許容帯 $3^K < 2^S \le (10/3)^K$ を満たす任意の原始非定数列 $\mathbf{a}$ に対し、任意の $\varepsilon > 0$ で有効定数 $c_\varepsilon > 0$ が存在して
>   $$Q(\mathbf{a}) \ge c_\varepsilon \, D(S, K)^{\frac{1}{2} - \varepsilon}$$
>   （より保守的な明示的下界として、すべての互いに素な $(S, K)$ に対し $Q(\mathbf{a}) \ge D(S, K)^{1/3}$）。

### 4.3 論理的含意と現行計算障壁との接続
- **含意定理（Lean 4 機械証明済み：`CollatzRigorous.conjecture_I_implies_no_nontrivial_cycles`）**：
  予想 (I-a)（弱形 $Q(\mathbf{a}) \ge 2$ で十分）は、**「正整数上の非自明なシラキュース周期軌道は一切存在しない」**ことを無条件に含意する。
- **Bařina (2025) + Hercher (2023) との連分数接続**（`exp1` 検算）：
  $\log_2 3$ の連分数収束分数 $p_n / q_n$（$p_n \ln 2 > q_n \ln 3$）と積公式 $n_{\min} < \frac{K}{3(S \ln 2 - K \ln 3)}$ により、$n = 21$（$K = 6{,}586{,}818{,}670$）では $n_{\min} < 2.169 \times 10^{20} < 2^{71}$ となり排除され、$2^{71} \approx 2.361 \times 10^{21}$ を初めて超えるのは第 23 収束分数 **$K = q_{23} = 137{,}528{,}045{,}312$, $S = p_{23} = 217{,}976{,}794{,}617$**（$n_{\min} < 5.101 \times 10^{22}$）である。

---

## 第 5 章：厳密予想 II（Tao シラキュース確率変数の臨界指数フーリエ減衰および $L^2$-特異性予想）

Tao (2022, Proposition 1.17) は高周波フーリエ振幅の最大値
$$M(n) := \max_{\substack{\xi \in \mathbb{Z}/3^n\mathbb{Z} \\ 3 \nmid \xi}} \left|\mathbb{E}\!\left[e\!\left(-\frac{\xi\,\mathbf{Syrac}(\mathbb{Z}/3^n\mathbb{Z})}{3^n}\right)\right]\right|$$
に対し超多項式減衰 $M(n) \ll_A n^{-A}$ を証明し、Remark 1.15 で指数減衰 $O(e^{-cn})$ の可能性を述べたが、最適指数も極値周波数の正体も未解明であった。

### 5.1 本研究の厳密計算による主要発見（$n \le 15$ 全スペクトル ＋ $n \le 900$ 厳密伝播）

定理 3 の $O(3^n)$ 厳密 IIR 漸化式を用いて、$n = 1 \dots 15$（最大 $L_{15} = 9{,}565{,}938$ 周波数）の**全高周波スペクトル**を完全計算し（`exp2b`）、さらに $n = 13$ を種とする厳密窓伝播（`guard = 70` vs `guard = 90` の相対誤差 `0.000e+00`、$n = 13, 14, 15$ 全スペクトルとの差 $\le 3.5 \times 10^{-18}$）によって **$n = 900$** まで追跡した（`exp2c`–`exp2f`）：

1. **2-冪極値周波数ロックオン現象**：$n = 1 \dots 15$ の**すべての $n$ において 1 例の例外もなく**、最大高周波フーリエ係数 $M(n)$ は純粋な 2 の冪乗周波数 $\xi^*(n) \equiv \pm 2^{k^*(n)} \pmod{3^n}$ で達成された。
2. **定数帯ロック**：$n = 200 \dots 900$ にわたり、指数ギャップ $n \log_2 3 - k^*(n)$ は幅 $1$ の定数帯 **$[6.24, 7.24]$**（平均 $6.737$、すなわち $2^{k^*} / 3^n \approx 0.0094$）に完全に固定された。これは「$k$ を上げることによる位相打ち消し増大」と「$k$ を下げることによる大偏差確率 $\mathbb{P}(S_n \le k)$ の指数損失」の均衡点である。
3. **普遍定数 $\Lambda_{\mathrm{Col}}$ への収束と対数補正**：

| $n$ | $\ln M_{\mathrm{pow2}}(n)$ | 区間勾配 $-\Delta\ln M / 100$ | 残差 $R(n) = \ln M + \Lambda_{\mathrm{Col}} n$ | $k^*(n)$ | $n \log_2 3 - k^*(n)$ |
|---:|---:|---:|---:|---:|---:|
| 15 | `-4.11754` | — | `-3.29285` | 18 | `5.774` |
| 100 | `-11.04692` | — | `-5.54897` | 152 | `6.496` |
| 200 | `-17.41734` | `0.0637042` | `-6.42145` | 310 | `6.993` |
| 300 | `-23.32362` | `0.0590628` | `-6.82978` | 469 | `6.489` |
| 500 | `-34.81943` | `0.0571970` | `-7.32970` | 786 | `6.481` |
| 700 | `-46.17093` | `0.0566519` | `-7.68530` | 1103 | `6.474` |
| 900 | `-57.45463` | `0.0563623` | `-7.97310` | 1420 | `6.466` |

- 漸近モデル比較（$n = 100 \dots 900$ マイルストーン）：
  - `H1`: $\ln M = a - \Lambda_{\mathrm{Col}} n - d \ln n$（$d \approx 1.061$）の残差二乗和 $\mathrm{RSS} = 1.54 \times 10^{-2}$ が、引き伸ばし指数型 $n^{1/3}$（$1.32 \times 10^{-1}$）や $n^{1/2}$（$2.38 \times 10^{-1}$）を **8 倍〜15 倍上回る精度**で圧倒。
  - ローリング 3 パラメータ回帰（$\ln M = a - c n - d \ln n$）では、$c_{\mathrm{free}}$ が $n=500\text{–}700$ の `0.055437` を極大として $n=600\text{–}800$ で `0.055418`、$n=700\text{–}900$ で `0.055382` へと**$\Lambda_{\mathrm{Col}} = 0.05497947\dots$ 方向へ折り返して接近**しつつあり、同時に $d_{\mathrm{free}}$ は `0.784 -> 0.797 -> 0.824` と $1$ 方向へ回帰している。
4. **プランシュレル・シェルエネルギーの非消滅**：$n = 6 \dots 15$ で $\operatorname{Shell}(n)$ は `0.46617 -> 0.46549 -> 0.46592 -> 0.46666 -> 0.46739 -> 0.46817 -> 0.46894 -> 0.46962 -> 0.47025 -> 0.47083` と推移し、隣接比 $\operatorname{Shell}(n)/\operatorname{Shell}(n-1)$ は `1.00167 -> 1.00165 -> 1.00144 -> 1.00136 -> 1.00122` と急速に $1$ へ減速している。

### 5.2 厳密予想 II の定式化

> [!IMPORTANT]
> **厳密予想 II（Tao シラキュース確率変数の臨界指数フーリエ減衰および $L^2$-特異性予想）**
>
> - **(II-a) 定量指数フーリエ減衰予想（Tao Remark 1.15 の定量化）**：絶対定数 $C > 0$ および $c_0 \ge \Lambda_{\mathrm{Col}} \approx 0.05497947$（保守的下界 $c_0 = 0.05$）が存在して、すべての $n \ge 1$ と $3 \nmid \xi$ に対し
>   $$\left|\mathbb{E}\!\left[e\!\left(-\frac{\xi\,\mathbf{Syrac}(\mathbb{Z}/3^n\mathbb{Z})}{3^n}\right)\right]\right| \le C \, e^{-c_0 n}.$$
> - **(II-b) 2-冪極値周波数ロック & 臨界指数同定予想**：十分大きいすべての $n$ に対し、最大値 $M(n)$ は純粋な 2 の冪乗周波数 $\xi \equiv \pm 2^{k^*(n)} \pmod{3^n}$（ここで $n \log_2 3 - k^*(n) = O(1)$、実測帯 $[6.24, 7.24]$）で達成され、漸近減衰極限
>   $$c^* := \lim_{n \to \infty} -\frac{1}{n} \ln M(n)$$
>   が存在して **$c^* = \Lambda_{\mathrm{Col}} = J(\log_2 3) \approx 0.0549794728\dots$**（多項式補正を含め $M(n) = \Theta(n^{-d} e^{-c^* n})$、または厳密許容帯 $c^* \in [\Lambda_{\mathrm{Col}}, 0.0556]$）を満たす。
> - **(II-c) 3-進極限測度の $L^2$-非可積分性予想**：高周波プランシュレル・シェル和 $\operatorname{Shell}(n) = \sum_{3 \nmid \xi} |\widehat{\mu_n}(\xi)|^2$ は正の有限極限 $S_\infty \in (0.47, 0.50)$ に収束する。結果として、射影極限測度 $\mu_\infty = \varprojlim \mu_n$ は $\mathbb{Z}_3$ 上の $L^2(\mathbb{Z}_3)$ 密度を持たず、
>   $$3^n \sum_{x \in \mathbb{Z}/3^n\mathbb{Z}} \mu_\infty(x + 3^n \mathbb{Z}_3)^2 = 1 + \sum_{k=1}^{n} \operatorname{Shell}(k) \sim S_\infty \, n \longrightarrow +\infty \qquad (n \to \infty).$$

### 5.3 解析的帰結と限界の明示
- **(II-a) の帰結**：Tao (2022) の Proposition 1.14 / Remark 1.18 と組み合わせることで、微細スケール振動評価が超多項式 $O_A(m^{-A})$ から**指数的 $O(e^{-c_0 m})$** へ強化され、Tao 証明における $3^m$ スケールの対数密度例外集合評価が超べき的に圧縮される。
- **誠実な限界明示**：予想 II はあくまで「確率変数モデル $\mathbf{Syrac}(\mathbb{Z}/3^n\mathbb{Z})$ の分布的混合」の最適定量的記述であり、単体では Chang (2026) の指摘する **Distributional-to-Pointwise Gap**（対数密度から自然密度・各点収束への昇格障壁）を直接は越えない。各点収束を直接含意する役割を担うのが次の予想 III である。

---

## 第 6 章：厳密予想 III（シラキュース 2-進付値の有効各点漂流・有限停止時間臨界予想）

### 6.1 大規模実測データ（$n \le 2\times 10^6$ 奇数全探索＋巨大記録保持数検証）

`exp3_syracuse_drift_and_mixing.py` により、$3 \le n \le 2{,}000{,}000$ の全奇数 $999{,}999$ 個および既知の超長期遅延・最大逸脱記録保持数（最大 $1.98 \times 10^{18}$）を精密計測した：

| 対象 | $\sigma_{\mathrm{Syr}}(n) / \ln n$ | $K_\infty(n) / \ln n$ | 圧縮総ステップ $/ \ln n$ | $\ln M(n) / \ln n$ | Mod-32 バースト終端 `(bit4=0, bit4=1)` |
|---|---:|---:|---:|---:|:---:|
| **理論大偏差臨界定数** | **$18.18861$** ($1/\Lambda_{\mathrm{Col}}$) | **$25.38543$** ($\gamma_{\mathrm{Syr},\infty}^*$) | **$41.67765$** ($\gamma_{\mathrm{BP}}$) | **$2.0000$**（漸近） | 均等（比率 $0.500$） |
| $3 \le n \le 2\times 10^6$ 最大値 | `11.2263` ($n=27$) / `10.1190` ($n \ge 10^3$) | `14.4152` ($n=1{,}723{,}519$) | `24.3038` | `2.4369` ($n=27$) | 長期軌道 139 本総計 `646 vs 666` (`0.4924`) |
| $n = 63{,}728{,}127$ | **`13.1885`** | **`19.8663`** | **`32.9435`** | `1.4746` | `(17, 7)` |
| $n = 989{,}345{,}275{,}647$ | `3.7653` | `18.3199` | `30.4848` | `1.2179` | `(16, 10)` |
| $n = 7{,}887{,}663{,}552{,}367$ | `1.4817` | `19.8004` | `32.8323` | `1.5062` | **`(28, 8)`** |
| $n = 1{,}980{,}976{,}057{,}694{,}848{,}447$ | `9.3045` | `12.9836` | `22.0270` | `2.0402` | `(12, 15)` |

**Chang (2026) との驚くべき整合**：一般の長期軌道 139 本の総計では mod-32 バースト終端（$n \equiv 1 \pmod 8$ での bit-4）が `0.4924` とほぼ完全に均等である一方、超長期遅延記録保持数（$63{,}728{,}127$ や $7{,}887{,}663{,}552{,}367$）では `(17, 7)`, `(28, 8)` と `bit4 = 0`（$n \equiv 1, 9 \pmod{32}$）への一時的極端偏りが遅延の主因として明瞭に観測された。

### 6.2 厳密予想 III の定式化

> [!IMPORTANT]
> **厳密予想 III（シラキュース 2-進付値の有効各点漂流・有限停止時間臨界予想）**
>
> - **(III-a) 有効各点漂流上界予想（純粋整数・反証可能形）**：すべての正の奇数 $n \ge 3$ に対して、ある $K \in \mathbb{N}$ が存在して
>   $$1 \le K \le 19 \lfloor \log_2 n \rfloor + 10 \qquad \text{かつ} \qquad 2^{A_K(n)} \cdot n^K > (3n + 1)^K$$
>   が成り立つ（より鋭い実数版：$K \le \lfloor \Lambda_{\mathrm{Col}}^{-1} \ln n \rfloor + 10 \approx \lfloor 18.18861 \ln n \rfloor + 10$；なお $\Lambda_{\mathrm{Col}}^{-1} \ln 2 \approx 12.6074 < 19$ ゆえ整数版は十分な余裕を持つ）。
> - **(III-b) 大偏差臨界極限予想（精密漸近形）**：
>   $$\limsup_{\substack{n \to \infty \\ n \text{ odd}}} \frac{\sigma_{\mathrm{Syr}}(n)}{\ln n} = \frac{1}{\Lambda_{\mathrm{Col}}} \approx 18.18860656\dots, \qquad \limsup_{\substack{n \to \infty \\ n \text{ odd}}} \frac{K_\infty(n)}{\ln n} = \gamma_{\mathrm{Syr},\infty}^* \approx 25.38542874\dots$$
> - **(III-c) Mod-32 バースト終端持続均衡予想**：すべての奇数 $n \ge 3$ に対し、上昇バースト（連続 $a_j = 1$）終了後に $n_j \equiv 1 \pmod 8$ へ到達する時刻列において、$n_j \equiv 17, 25 \pmod{32}$（bit-4 = 1）の出現比率が $\frac{1}{2} - \varepsilon$ を下回る状態は無限には持続せず、特にバースト終端系列の長期下極限密度は常に $\frac{1}{2}$ を下回らない（少なくとも発散阻止に必要な臨界比率を超える）。

### 6.3 論理的含意（Lean 4 機械証明済み）
- **含意定理（`CollatzRigorous.conjecture_III_quant_implies_collatz`, `conjecture_III_implies_collatz`）**：
  予想 (III-a)（さらには上界を落とした単なる有限ステップ漂流条件）が成り立てば、**すべての正整数 $m \ge 1$ に対してある $t \ge 0$ で $\operatorname{Col}^t(m) = 1$（完全なコラッツ予想）**が 100% 厳密に導かれる。

---

## 第 7 章：論理的含意マップと研究ロードマップ

```mermaid
flowchart TD
    U["普遍定数 Lambda_Col = J(log2 3) ~ 0.05497947"]

    U --> C1["厳密予想 I: 算術的サイクル分母剛性 Q(a) >= 5 / D^eta"]
    U --> C2["厳密予想 II: Tao フーリエ臨界指数減衰 M(n) ~ n^-d exp(-Lambda_Col * n) & Shell -> S_inf"]
    U --> C3["厳密予想 III: 有効各点シラキュース漂流 2^A_K * n^K > (3n+1)^K"]

    C1 -- "Lean 4 機械証明済み (CycleRigidity.lean)" --> T1["非自明正整数サイクル非存在"]
    C2 -- "Tao Prop 1.14 / Remark 1.18" --> T2["3-進微細スケール振動の指数評価 O(exp(-c0*m)) & mu_inf not in L^2(Z_3)"]
    C3 -- "Lean 4 機械証明済み (DriftReduction.lean)" --> T3["完全なコラッツ予想 (全正整数が 1 へ収束)"]

    T3 --> T1
```

### 実際に次の一手として着手可能な検証・証明ターゲット

1. **予想 II の無条件部分証明（最も突破可能性が高いフロント）**：
   定理 3 で発見した 1 次周期 IIR 漸化式 $F_n(u+1) = \frac{1}{2}(F_n(u) + g_n(u))$ を直接解析し、(i) $\xi = 2^{k^*(n)}$ における厳密下界 $M(n) \ge c\, n^{-d} e^{-\Lambda_{\mathrm{Col}} n}$ の証明（すなわち **「$c^* \le \Lambda_{\mathrm{Col}}$」の無条件証明**！）、および (ii) プランシュレル・シェル相関項 $\sum \operatorname{Re}(F_n(u)\overline{g_n(u)})$ の符号・減衰評価による **$\mu_\infty \notin L^2(\mathbb{Z}_3)$ の無条件証明**を目指すのが極めて有望である。
2. **予想 I の計算拡張と素因数篩**：
   $K = 14 \dots 25$ の互いに素な臨界対 $(K, S)$（例：$(17, 27), (19, 31), (23, 37)$）に対し、Zsigmondy 原始素因数 $p \mid (2^S - 3^K)$ の剰余類で Meet-in-the-Middle 探索を行い、べき的剛性指数 $\eta$ の実証範囲を拡大する。
3. **予想 III の反例探索（Falsification Test）**：
   既知の最大遅延記録生成法（$2^k - 1$ 型初期値および逆ツリー探索による高 1-比率前像生成）を用い、$K \le \lfloor 18.1886 \ln n \rfloor + 10$ に違反する極端初期値が存在しないかを検証する。
