# Complete Resolution of All Section 10 Conjectures in `arXiv:2611.38934`

2026年11月28日に arXiv に投稿された論文
**Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia**,
*"Inequalities and Parity Biases involving Partitions with Parts Separated by Parity"* (`arXiv:2611.38934`)
の **Section 10 に提示されたすべての未解決予想（Conjecture 10.1 の両主張、Remark 10.2、Conjecture 10.3 の両主張）** を完全に証明し、外部依存ゼロ（Mathlib 不使用）の純粋 Lean 4（`v4.36.0`）で機械検証したリポジトリです。

すべての主定理において `sorry` / `axiom` / `native_decide` / `unsafe` / `partial` は一切使用しておらず、依存公理は Lean 4 標準公理（`propext`, `Classical.choice`, `Quot.sound`）のみです。

## 証明した全主定理一覧

| 対象 | 規約 | 主張 | Lean 4 定理名 |
|---|---|---|---|
| **Remark 10.2** | (BW) | すべての $m \ge 1$ に対し $q_{ed}^{ou}(2m) \le p(m)$ | `ParityBias.remark_10_2` |
| **Conjecture 10.1 (Part 1, 式 10.1)** | (BW) | すべての偶数 $n > 6$ に対し $q_{od}^{eu}(n) > q_{ed}^{ou}(n)$ | `ParityBias.conjecture_10_1` |
| **Conjecture 10.1 (Part 2)** | (A) | すべての奇数 $n > 15$ に対し $q_{ed}^{ou}(n) > q_{od}^{eu}(n)$ | `ParityBias.conjecture_10_1_part2` |
| **Conjecture 10.3 (Part 1)** | (A) | すべての偶数 $n \ge 2$ に対し $q_{eu}^{od}(n) > 5\,q_{od}^{eu}(n)$ | `ParityBias.conjecture_10_3_part1` |
| **Conjecture 10.3 (Part 2)** | (BW) | $n = 23$ およびすべての $n \ge 25$ に対し $p_{ou}^{ed}(n) > 2\,p_{ed}^{ou}(n)$ | `ParityBias.conjecture_10_3_part2` |

## 各証明の概要

1. **Conjecture 10.1 Part 1 & Remark 10.2**（`ParityBias/Conjecture10_1.lean`）
   - 階段引き算と長さ保存の明示的単射 $\Psi : Q_{ed}^{ou,(\mathrm{BW})}(2m) \hookrightarrow P(m)$ により $q_{ed}^{ou}(2m) \le p(m)$ を証明。
   - $P(m) \hookrightarrow Q_{od}^{eu,(\mathrm{BW})}(2m)$（各パーツの 2 倍）と明示的証人 $(2m-3, 3)$ により $p(m) < q_{od}^{eu}(2m)$（$m \ge 4$）を得て結論。

2. **Conjecture 10.1 Part 2**（`ParityBias/Conjecture10_1_Part2.lean`, `ParityBias/Conjecture10_1_Part2_Cert.lean`）
   - $n = 2m + 1$ に対し、ストリップ空間間の明示的単射 $\varphi_{\mathrm{main}} : O(m) \setminus \mathrm{Bad}(m) \hookrightarrow E(m) \setminus \mathrm{Unused}(m)$ を構成し、$q_{od}^{eu,(A)}(2m+1) + |\mathrm{Unused}(m)| \le q_{ed}^{ou,(A)}(2m+1) + |\mathrm{Bad}(m)|$ に帰着。
   - $m \ge 188$：無限ギャップフリー・タイリング（$d = (s), (s,1), (s,2,1), (s,3,2), (s,3,2,1)$）、2 つの直接構成、8 つの鳩の巣ギャップ引き算クラスからなる明示的単射 $\mathrm{mapAll} : \mathrm{Bad}(m) \hookrightarrow \mathrm{Unused}(m)$（明示的左逆写像 $\mathrm{invAll}$ 付き）と長さ 6 の証人 $d = (q, 5, 4, 3, 2, 1)$ により $|\mathrm{Bad}(m)| < |\mathrm{Unused}(m)|$ を証明。
   - $8 \le m \le 187$：二分木テーブルに基づくカーネル検証済み DP 証明書により直接検証。

3. **Conjecture 10.3 Part 1**（`ParityBias/Conjecture10_3_1.lean`）
   - 偶数 $n = 2m$ に対し、まず $q_{od}^{eu,(A)}(2m) + p(m) \le q_{eu}^{od,(A)}(2m)$ を明示的単射で証明し、$4\,q_{od}^{eu,(A)}(2m) < p(m)$ へ帰着。
   - $m \ge 22$：長さ・剰余類で分離された 4 コピーの明示的単射（合計 $4$ 倍）＋証人により $4\,q_{od}^{eu,(A)}(2m) < p(m)$ を証明。
   - $1 \le m \le 21$：検証済み高速分割数計算により直接確認。

4. **Conjecture 10.3 Part 2**（`ParityBias/Conjecture10_3_2.lean`, `ParityBias/Conjecture10_3_2_Cert.lean`）
   - 階段全単射により $p_{ou}^{ed,(\mathrm{BW})}(n)$ と $p_{ed}^{ou,(\mathrm{BW})}(n)$ を奇数分割数 $p_o^{(\ge s)}, q_o^{(\ge s)}$ の厳密な和として表し、$s \ge 2$ の全項を 3 行の木展開補題で一挙に相殺。
   - $n \ge 820$：残余 $R(n) = q_o(n) + 2q_o(n-1) + 2q_o(n-2) + 2q_o(n-3)$ を、長パーツ用の 3-to-1 シフト単射と短パーツ用の 7 層鳩の巣ギャップ引き算単射により $\sum_{s=2}^{11} p_o(n - c_s)$ へ厳密に埋め込む。
   - $n \in \{23, 25, \dots, 819\}$：検証済み DP 証明書により直接確認。

## ファイル構成と検証方法

- `ParityBias/Partitions.lean`：分割の定義、重複なし全列挙 `partitions n`、単射による濃度比較補題
- `ParityBias/Conjecture10_1.lean`：`remark_10_2`, `p_lt_q_od_eu`, `conjecture_10_1`
- `ParityBias/Conjecture10_1_Part2_Cert.lean` / `ParityBias/Conjecture10_1_Part2.lean`：`conjecture_10_1_part2`
- `ParityBias/Conjecture10_3_1.lean`：`conjecture_10_3_part1`
- `ParityBias/Conjecture10_3_2_Cert.lean` / `ParityBias/Conjecture10_3_2.lean`：`conjecture_10_3_part2`
- `ParityBias.lean`：全証明モジュールの統合エクスポート
- `Verify.lean`：全主定理の型チェック、`#print axioms` による公理監査、および小値数値照合

```powershell
lake build
lake env lean Verify.lean
```
