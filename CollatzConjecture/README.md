# コラッツ予想 厳密予想プログラム（Collatz Rigorous Conjecture Suite）

本ディレクトリは、コラッツ予想（$3n+1$ 問題）に関する最新の一次研究成果（Terence Tao 2022, Christian Hercher 2023, David Bařina 2025, Edward Y. Chang 2026, Lagarias–Weiss 1992, Bernstein–Lagarias 1996 等）を基盤に、**実際に数理研究・計算検証・証明戦略に利用できる厳密予想体系**を構築・検証した独立プロジェクトです。

すべての予想は**反証可能な明示的ステートメント**で定式化されており、
1. **Python による厳密・大規模計算実験**（最大 $n = 900$ の 3-進フーリエ伝播、臨界線上の有理サイクル全探索、$2 \times 10^6$ 奇数全探索＋巨大記録保持数検証）による定量的裏付け、および
2. **外部依存ゼロの純粋 Lean 4（`v4.36.0`）による機械検証**（`sorry` / `axiom` / `native_decide` 一切なし）による基盤定理および「予想 $\implies$ 非自明サイクル非存在 / 完全コラッツ予想」の論理的含意証明
を備えています。

---

## 核心の発見と統一構造

本プログラムの中心にあるのは、シラキュース写像の 2-進付値幾何分布 $a_i \sim \mathrm{Geom}(1/2)$ の Cramér 大偏差レート関数 $J(\alpha) = \alpha \ln 2 + (\alpha - 1)\ln(\alpha - 1) - \alpha \ln \alpha$ を臨界点 $\alpha = \log_2 3$ で評価した**普遍コラッツ・エントロピー定数**です：

$$\Lambda_{\mathrm{Col}} := J(\log_2 3) = \ln 3 + (\log_2 3 - 1)\ln(\log_2 3 - 1) - (\log_2 3)\ln(\log_2 3) \approx 0.05497947281081707\dots$$

この単一の定数 $\Lambda_{\mathrm{Col}}$ が、コラッツ予想の 3 つの異なる戦線を貫きます：

| 厳密予想 | 対象領域 | $\Lambda_{\mathrm{Col}}$ の役割 | 論理的含意 | 検証状況 |
|---|---|---|---|---|
| **予想 I**（算術的サイクル分母剛性） | Böhm–Sontacchi サイクル方程式 $D \mid W(\mathbf{a})$ | 許容パリティ列密度の消滅指数 $e^{-\Lambda_{\mathrm{Col}} K}$ | **非自明正整数サイクル非存在** | Lean 4 機械証明済み（含意）＋ $18{,}778$ 原始軌道全探索 |
| **予想 II**（Tao フーリエ臨界指数減衰・$L^2$ 特異性） | $\mathbf{Syrac}(\mathbb{Z}/3^n\mathbb{Z})$ の高周波スペクトル | 極値周波数 $\xi^* = \pm 2^{k^*}$ の指数減衰率 $c^* \approx \Lambda_{\mathrm{Col}}$ | Tao (2022) Prop 1.14/1.17 の指数強化・$\mu_\infty \notin L^2(\mathbb{Z}_3)$ | **新発見の $O(3^n)$ 厳密 IIR 漸化式**により $n \le 15$ 全スペクトル＋$n \le 900$ 厳密検証 |
| **予想 III**（有効各点シラキュース漂流・停止時間） | 各点 2-進付値和 $A_K(n)$ と有限停止時間 | 初回停止時間臨界定数 $C_{\mathrm{Syr}}^* = 1/\Lambda_{\mathrm{Col}} \approx 18.1886$ | **完全なコラッツ予想全体** | Lean 4 機械証明済み（含意）＋ $10^6$ 奇数＆巨大記録検証 |

---

## ファイル構成

- [`RIGOROUS_CONJECTURES.md`](RIGOROUS_CONJECTURES.md) — **本論：厳密予想書**（全定義、無条件定理 1–3 の証明、厳密予想 I–III の定式化、全実験データ、論理含意図、攻撃戦略）
- [`REFERENCES.md`](REFERENCES.md) — 一次参考文献・DOI/arXiv ID・既知定数リファレンス（15 文献）
- `experiments/` — 再現可能な Python 厳密計算スクリプト群
  - `exp1_cycle_rigidity.py` — $\Lambda_{\mathrm{Col}}$ 高精度計算、$\log_2 3$ 連分数収束分数と Bařina ($2^{71}$)/Hercher ($q_{23} \approx 1.375 \times 10^{11}$) 検証、臨界線有理サイクル分母全探索
  - `exp2_tao_fourier_decay.py` — Tao フーリエ係数の $O(3^n)$ 厳密 IIR 漸化式実装（$n \le 4$ で厳密 PMF DFT と誤差 $\le 3.6 \times 10^{-16}$ 照合、$n = 1\dots 13$ 全スペクトル）
  - `exp2b_deep_fourier_probe.py` — $n = 1\dots 15$（$L_{15} = 9{,}565{,}938$ 周波数）全スペクトル＆プランシュレル・シェルエネルギー解析
  - `exp2c_power2_exact_to_n70.py` / `exp2d_asymptotic_to_n220.py` / `exp2e_ultra_n450.py` / `exp2f_n900_discrimination.py` — 厳密窓伝播による $n = 900$ までの極値周波数 $\xi^*(n) = \pm 2^{k^*(n)}$ 漸近解析
  - `exp3_syracuse_drift_and_mixing.py` — Lagarias–Weiss 大偏差定数高精度導出、$n \le 2\times 10^6$ 奇数全探索、巨大記録保持数検証、Chang (2026) mod-32 bit-4 バランス計測
  - `run_all.py` — 全実験一括再実行ランナー
- `data/` — 全実験の厳密出力 JSON データ
- `lean/` — 独立した純粋 Lean 4（`v4.36.0`, Mathlib 不使用）機械検証プロジェクト
  - `CollatzRigorous/Defs.lean` — コラッツ／シラキュース写像、2-進付値 `v2`、基本線形恒等式 `syrIter_fundamental_eq`
  - `CollatzRigorous/DriftReduction.lean` — 無降下上界、漂流閾値降下補題、**`conjecture_III_implies_collatz`**
  - `CollatzRigorous/CycleRigidity.lean` — Böhm–Sontacchi 公式、巡回シフト GCD 不変性、最小周期原始性、**`conjecture_I_implies_no_nontrivial_cycles`**
  - `Verify.lean` — 全定理の型チェック・`#print axioms` 公理監査・小値評価

---

## 再現・検証コマンド

### 1. Lean 4 機械検証（外部依存ゼロ）
```powershell
Set-Location 'c:\未解決問題\CollatzConjecture\lean'
lake build
lake env lean Verify.lean
```

### 2. Python 数値実験の再実行
```powershell
# 高速確認（主要 4 スクリプト）
python 'c:\未解決問題\CollatzConjecture\experiments\run_all.py' --quick

# 全実験（n = 900 精密漸近検証を含む）
python 'c:\未解決問題\CollatzConjecture\experiments\run_all.py'
```
