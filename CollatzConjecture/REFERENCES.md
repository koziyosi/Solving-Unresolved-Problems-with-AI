# 参考文献・一次資料リファレンス（コラッツ予想 厳密予想プログラム）

本プロジェクトの厳密予想体系・計算実験・Lean 4 形式検証で直接参照・使用する主要文献、厳密定理、検証上限、および基本定数の一覧である。

---

## 1. 最新の計算検証・非自明サイクル下界（2023–2026）

1. **David Bařina (2025)**, *"Improved verification limit for the convergence of the Collatz conjecture"*, **The Journal of Supercomputing**, Vol. 81, No. 1, Article 810, pp. 1–14, DOI: `10.1007/s11227-025-07337-0` (Accepted April 21, 2025).
   - **主結果**：すべての正整数 $n < 2^{71} \approx 2.36118 \times 10^{21}$ のコラッツ軌道が自明サイクル $\{1, 4, 2\}$ へ収束することを欧州スーパーコンピュータ群と GPU 実装（初期 CPU 実装比 $1{,}335\times$ 高速化）で完全検証。4 件の新規 Path Record を発見。

2. **Christian Hercher (2023)**, *"There are no Collatz $m$-cycles with $m \le 91$"*, **Journal of Integer Sequences**, Vol. 26, Article 23.3.5 (arXiv:2201.00406 / 2023 Corrigendum).
   - **主結果**：局所最小個数（増加ラン数）$m \le 91$ の非自明コラッツ $m$-サイクルは存在しない（すなわち任意の非自明サイクルは $m \ge 92$）。さらに全整数 $n \le 3 \cdot 2^{69} = 1536 \cdot 2^{60}$ の収束検証が済めば、任意の非自明サイクルの奇数元個数 $K$ が $K \ge 1.375 \times 10^{11}$（正確には $\log_2 3$ の連分数第 23 収束分数 $q_{23} = 137{,}528{,}045{,}312$ に対応）を満たすことを証明。Bařina (2025) の $2^{71} > 3 \cdot 2^{69}$ によりこの閾値が達成された。

3. **John Simons and Benne de Weger (2005)**, *"Theoretical and computational bounds for $m$-cycles of the $3n+1$-problem"*, **Acta Arithmetica**, Vol. 117, No. 1, pp. 51–70.
   - **主結果**：Baker 型対数一次形式下界（Rhin 1987, Laurent–Mignotte–Nesterenko 1995）と同時ディオファントス近似・計算検証を統合し、$m \le 68$（後の計算上限更新で $m \le 75, 76$）の非自明 $m$-サイクルを排除。

4. **Shalom Eliahou (1993)**, *"The $3x+1$ problem: new lower bounds on nontrivial cycle lengths"*, **Discrete Mathematics**, Vol. 118, pp. 45–56.
   - **主結果**：積公式 $\prod_{j=0}^{K-1}(3 + 1/n_j) = 2^S$ と $\log_2 3$ の連分数収束分数を用い、当時の検証上限から周期長 $p \ge 17{,}087{,}915$（$p = 301{,}994a + 17{,}087{,}915b + 85{,}137{,}581c$, $b \ge 1, ac = 0$）を導出。

5. **Corrado Böhm and Giovanna Sontacchi (1978)**, *"On the existence of cycles of given length in integer sequences like $x_{n+1} = x_n/2$ if $x_n$ even, and $x_{n+1} = 3x_n+1$ otherwise"*, **Atti della Accademia Nazionale dei Lincei**, Vol. 64, pp. 260–264.
   - **主結果**：周期軌道の存在と指数ディオファントス方程式 $n_0 (2^S - 3^K) = W(\mathbf{a})$ の同値性を確立。

---

## 2. 確率論・3-進フーリエ解析・構造帰着の最先端（2019–2026）

6. **Terence Tao (2022)**, *"Almost all orbits of the Collatz map attain almost bounded values"*, **Forum of Mathematics, Pi**, Vol. 10, e24 (arXiv:1909.03562, 2019).
   - **Theorem 1.3**：$\lim_{N\to\infty} f(N) = +\infty$ なる任意の関数 $f$ に対し、対数密度 1 のほとんどすべての $N \in \mathbb{N}_+$ で $\operatorname{Col}_{\min}(N) < f(N)$。
   - **Proposition 1.14 & Proposition 1.17**：シラキュース確率変数 $\mathbf{Syrac}(\mathbb{Z}/3^n\mathbb{Z})$ の高周波フーリエ係数（$3 \nmid \xi$）に対し、任意の $A > 0$ で超多項式減衰 $|\mathbb{E}[e(- \xi\,\mathbf{Syrac}(\mathbb{Z}/3^n\mathbb{Z})/3^n)]| \ll_A n^{-A}$ を 2 次元再生過程で証明。
   - **Remark 1.15 & Remark 1.18**：ランダムモデルから指数減衰 $O(e^{-cn})$ が予測されるが未証明であること、および高周波フーリエ減衰と微細スケール振動 $\operatorname{Osc}_{n-1,n}$ の直接的結合を指摘。

7. **Edward Y. Chang (2026)**, *"Exploring Collatz Dynamics with Human-LLM Collaboration"* (`arXiv:2603.11066`) および *"A Structural Reduction of the Collatz Conjecture to One-Bit Orbit Mixing"* (`arXiv:2603.25753`).
   - **主結果**：29 の数理パラダイムにおける「分布的収束から各点収束へのギャップ（Distributional-to-Pointwise Gap）」を定式化。さらに **Map Balance Theorem**（深さ $K \ge 5$ でギャップ開始剰余類 $3 \pmod 8$ と $7 \pmod 8$ の個数差がちょうど 1）を証明し、コラッツ予想を支配的剰余類 $n \equiv 1 \pmod 8$ での **bit-4（$\bmod 32$）の 1-ビット軌道混合問題** へ構造帰着。

---

## 3. 停止時間・大偏差・2-進共役・差分不等式・超越数論・決定不能性

8. **Riho Terras (1976)**, *"A stopping time problem on the positive integers"*, **Acta Arithmetica**, Vol. 30, pp. 241–252.
   - **主結果**：ほとんどすべて（自然密度 1）の正整数が有限停止時間 $\sigma(n) < \infty$ を持つことを証明。係数停止時間予想 $\kappa(n) = \sigma(n)$ を提唱。

9. **Jeffrey C. Lagarias and Alan Weiss (1992)**, *"The $3x+1$ problem: Two stochastic models"*, **The Annals of Applied Probability**, Vol. 2, No. 1, pp. 229–261.
   - **主結果**：ランダムウォーク／分岐過程モデルと Cramér の大偏差定理により、圧縮総停止時間の臨界定数 $\gamma_{\mathrm{BP}} = (\ln 2 - r_H \ln 3)^{-1} \approx 41.6776476557$（$r_H \approx 0.6090897679$）、および最大軌道逸脱 $M(n) \asymp n^2$ のスケーリング則を導出。

10. **Daniel J. Bernstein and Jeffrey C. Lagarias (1996)**, *"The $3x+1$ conjugacy map"*, **Canadian Journal of Mathematics**, Vol. 48, No. 6, pp. 1154–1169.
    - **主結果**：2-進整数環 $\mathbb{Z}_2$ 上で圧縮写像 $T$ を 2-進シフト $S$ と共役にする唯一の同相写像 $\Phi$（$Q_\infty$）を解析し、周期性予想 $\Phi(\mathbb{Q} \cap \mathbb{Z}_2) = \mathbb{Q} \cap \mathbb{Z}_2$ および奇数不動点予想を定式化。

11. **Ilia Krasikov and Jeffrey C. Lagarias (2003)**, *"Bounds for the $3x+1$ problem using difference inequalities"*, **Acta Arithmetica**, Vol. 109, No. 3, pp. 237–258.
    - **主結果**：差分不等式系により、$x$ 以下で $1$ に到達する正整数の個数 $\pi_1(x)$ に対し $\pi_1(x) \ge c\,x^{0.84}$ を証明。

12. **David Applegate and Jeffrey C. Lagarias (2003)**, *"Lower bounds for the total stopping time of $3x+1$ iterates"*, **Mathematics of Computation**, Vol. 72, pp. 1035–1049.
    - **主結果**：平均総停止時間定数 $\gamma_{\mathrm{avg}} = 2 / \ln(4/3) \approx 6.952119$ と分岐過程定数 $\gamma_{\mathrm{BP}} \approx 41.677647$ に基づく無限個の長軌道族の解析。

13. **Jeffrey C. Lagarias (ed.) (2010)**, ***The Ultimate Challenge: The $3x+1$ Problem***, American Mathematical Society.
    - **主内容**：$3x+1$ 問題の包括的サーベイ、Tomás Oliveira e Silva による計算記録・Path Records、および主要部分予想の体系的整理。

14. **Georges Rhin (1987)** (*Approximants de Padé et mesures effectives d'irrationalité*) & **Michel Laurent, Maurice Mignotte, Yuri Nesterenko (1995)** (*"Formes linéaires en deux logarithmes et déterminants d'interpolation"*, J. Number Theory, Vol. 55, pp. 285–321).
    - **主結果**：2 つの対数の一次形式 $|S \ln 2 - K \ln 3|$ の明示的下界を与え、非自明 $m$-サイクル排除の超越数論的基盤を提供。

15. **John H. Conway (1972)** (*"Unpredictable iterations"*) & **Stuart A. Kurtz and Janos Simon (2007)** (*"The undecidability of the generalized Collatz problem"*, TAMC 2007, LNCS 4484, pp. 542–553).
    - **主結果**：一般化コラッツ問題の全入力停止判定が $\Pi_2^0$-完全（計算不能）であることを証明。
