# Complete Resolution of All Section 10 Conjectures in `arXiv:2611.38934`

**[English](#english) | [日本語](#日本語)**

---

<a id="english"></a>

## Overview (English)

This repository contains complete, explicit combinatorial proofs—formally verified from first principles in pure **Lean 4 (`v4.36.0`)** with **zero external library dependencies** (not even `Mathlib`)—resolving **all open conjectures and numerical observations in Section 10** of the preprint:

> **Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia**,  
> *"Inequalities and Parity Biases involving Partitions with Parts Separated by Parity"* ([`arXiv:2611.38934`](https://arxiv.org/abs/2611.38934), posted November 28, 2026).

* **Companion Manuscript (PDF)**: [`paper/main.pdf`](paper/main.pdf) (AMS LaTeX source: [`paper/main.tex`](paper/main.tex))
* **Author**: Sora Kojima (National Institute of Technology, Hakodate College, Japan)
* **Soundness & TCB**: Zero occurrences of `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, or `extern`. Every finite decidable check runs directly inside Lean's logical kernel (`decide`), and `#print axioms` confirms that all main theorems depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Formally Verified Main Theorems

| Target in `arXiv:2611.38934` | Convention | Mathematical Statement | Lean 4 Theorem |
|---|---|---|---|
| **Remark 10.2** | (BW) | $q_{ed}^{ou}(2m) \le p(m)$ for all $m \ge 1$ | `ParityBias.remark_10_2` |
| **Conjecture 10.1 (Part 1, Eq. 10.1)** | (BW) | $q_{od}^{eu}(n) > q_{ed}^{ou}(n)$ for all even $n > 6$ *(sharp at $n = 6$)* | `ParityBias.conjecture_10_1` |
| **Conjecture 10.1 (Part 2)** | (A) | $q_{ed}^{ou}(n) > q_{od}^{eu}(n)$ for all odd $n > 15$ *(sharp at $n = 15$)* | `ParityBias.conjecture_10_1_part2` |
| **Conjecture 10.3 (Part 1)** | (A) | $q_{eu}^{od}(n) > 5\,q_{od}^{eu}(n)$ for all even $n \ge 2$ *(multiplier $5$ sharp at $n = 8$)* | `ParityBias.conjecture_10_3_part1` |
| **Conjecture 10.3 (Part 2)** | (BW) | $p_{ou}^{ed}(n) > 2\,p_{ed}^{ou}(n)$ for $n = 23$ and all $n \ge 25$ *(fails for $1 \le n \le 22$ and $n = 24$)* | `ParityBias.conjecture_10_3_part2` |

### Summary of Proof Techniques

1. **Remark 10.2 & Conjecture 10.1, Part 1** (`ParityBias/Conjecture10_1.lean`)
   - Halving-and-staircase compression yields an explicit invertible injection $\Psi : Q_{ed}^{ou,(\mathrm{BW})}(2m) \hookrightarrow P(m)$ encoding $(r, \ell)$ via $r = \min(\lfloor L/3 \rfloor, \mathrm{mult}_1(\mu))$, proving $q_{ed}^{ou}(2m) \le p(m)$ for all $m \ge 1$.
   - Combining $\Psi$ with part-doubling $\mu \mapsto 2\mu : P(m) \hookrightarrow Q_{od}^{eu,(\mathrm{BW})}(2m)$ and the odd witness $(2m-3, 3)$ gives $q_{ed}^{ou}(2m) \le p(m) < q_{od}^{eu}(2m)$ for all $m \ge 4$ ($n > 6$).

2. **Conjecture 10.1, Part 2** (`ParityBias/Conjecture10_1_Part2.lean`, `ParityBias/Conjecture10_1_Part2_Cert.lean`)
   - For odd $n = 2m + 1$, a primary defect-cancellation injection $\varphi_{\mathrm{main}} : \mathcal{O}(m) \setminus \mathrm{Bad}_0(m) \hookrightarrow \mathcal{E}(m) \setminus \mathrm{Unused}(m)$ reduces the theorem to $|\mathrm{Bad}(m)| < |\mathrm{Unused}(m)|$.
   - For $m \ge 188$, an explicit invertible injection $\Phi_m : \mathrm{Bad}(m) \hookrightarrow \mathrm{Unused}(m)$—combining two low-gap shifts, an infinite gap-free interval tiling indexed by $s = \lfloor (D + 3u + 1)/(2u + 2) \rfloor \ge 2$, and telescoping pigeonhole gap-subtraction on eight sporadic $(u, D)$ pairs—together with a length-$6$ witness $d = (q, 5, 4, 3, 2, 1)$ proves $|\mathrm{Bad}(m)| < |\mathrm{Unused}(m)|$.
   - For $8 \le m \le 187$, LSB-indexed binary-tree dynamic-programming certificates (`BinTree`) verify the inequality directly inside Lean's kernel.

3. **Conjecture 10.3, Part 1** (`ParityBias/Conjecture10_3_1.lean`)
   - For even $n = 2m$, disjointness of the odd-staircase transfer image (which always contains an odd part) and doubled partitions $2\mu$ gives $q_{od}^{eu,(\mathrm{A})}(2m) + p(m) \le q_{eu}^{od,(\mathrm{A})}(2m)$.
   - For $m \ge 22$, a 4-copy multi-embedding $\Psi_4 : Q_{od}^{eu,(\mathrm{A})}(2m) \times \{0,1,2,3\} \hookrightarrow P(m) \setminus \{(m)\}$ encodes both $r$ and the color $c \in \{0,1,2,3\}$ into $k = 4(r-1) + c = \mathrm{mult}_1(\mu)$, proving $4\,q_{od}^{eu,(\mathrm{A})}(2m) < p(m)$ (checked in-kernel for $1 \le m \le 21$).

4. **Conjecture 10.3, Part 2** (`ParityBias/Conjecture10_3_2.lean`, `ParityBias/Conjecture10_3_2_Cert.lean`)
   - Exact odd-staircase decompositions express $p_{ou}^{ed,(\mathrm{BW})}(n)$ and $p_{ed}^{ou,(\mathrm{BW})}(n)$ in terms of $p_o^{(\ge s)}(n - s^2)$ and $q_o^{(\ge s)}(n - s^2), q_o^{(\ge s)}(n - 2 - s^2)$. Iterating the three-line tree-expansion inequality $q_o^{(\ge r)}(x) \le q_o^{(\ge r)}(x-2) + q_o^{(\ge r \dot{-} 1)}(x-3)$ five times cancels all $s \ge 2$ terms uniformly and leaves ten surplus terms $\sum_{c \in \mathcal{C}} p_o(n - c)$.
   - For $n \ge 820$, a residue-separated 3-to-1 shift map on long partitions and seven telescoping pigeonhole injections on bounded-length partitions strictly embed the seven $s \in \{0,1\}$ residual debt terms $R(n)$ into the ten surplus terms. The finite range $n \in \{23, 25, \dots, 819\}$ is proved via kernel-verified `BinTree` recurrence certificates.

### Repository Structure & Verification

* `ParityBias/Partitions.lean`: First-principles definition of integer partitions, duplicate-free enumerator `partitions n`, and injective cardinality lemmas.
* `ParityBias/Conjecture10_1.lean`: Proofs of `remark_10_2`, `p_lt_q_od_eu`, and `conjecture_10_1`.
* `ParityBias/Conjecture10_1_Part2_Cert.lean` & `ParityBias/Conjecture10_1_Part2.lean`: Proof of `conjecture_10_1_part2`.
* `ParityBias/Conjecture10_3_1.lean`: Proof of `conjecture_10_3_part1`.
* `ParityBias/Conjecture10_3_2_Cert.lean` & `ParityBias/Conjecture10_3_2.lean`: Proof of `conjecture_10_3_part2`.
* `ParityBias.lean`: Root module exporting all theorems.
* `Verify.lean`: Standalone type-check, `#print axioms` audit, and small-value sanity evaluations.
* `paper/main.pdf` & `paper/main.tex`: Complete 20-page mathematical manuscript documenting all proofs and formalization details.

To build and verify from scratch (requires [`elan`](https://github.com/leanprover/elan); `lean-toolchain` automatically selects `leanprover/lean4:v4.36.0`):

```bash
lake build
lake env lean Verify.lean
```

### Human and AI Disclosure

Following the transparent disclosure practice of Alanazi, Kalita, Mahanta, and Saikia (`arXiv:2611.38934`, Section 1), the combinatorial proof constructions, all 13,608 lines of pure Lean 4 formal proof code, and the LaTeX manuscript exposition were generated by agentic large language model systems under the direction, specification auditing, and independent kernel verification of the author; see Section 1 of [`paper/main.pdf`](paper/main.pdf) for the full disclosure.

---

<a id="日本語"></a>

## 概要（日本語）

2026年11月28日に arXiv に投稿された論文
**Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia**,
*"Inequalities and Parity Biases involving Partitions with Parts Separated by Parity"* ([`arXiv:2611.38934`](https://arxiv.org/abs/2611.38934))
の **Section 10 に提示されたすべての未解決予想（Conjecture 10.1 の両主張、Remark 10.2、Conjecture 10.3 の両主張）** を完全に証明し、外部依存ゼロ（Mathlib 不使用）の純粋 Lean 4（`v4.36.0`）で機械検証したリポジトリです。

* **論文原稿（PDF）**: [`paper/main.pdf`](paper/main.pdf)（LaTeX ソース: [`paper/main.tex`](paper/main.tex)）
* すべての主定理において `sorry` / `axiom` / `native_decide` / `unsafe` / `partial` は一切使用しておらず、依存公理は Lean 4 標準公理（`propext`, `Classical.choice`, `Quot.sound`）のみです。

### 証明した全主定理一覧

| 対象 | 規約 | 主張 | Lean 4 定理名 |
|---|---|---|---|
| **Remark 10.2** | (BW) | すべての $m \ge 1$ に対し $q_{ed}^{ou}(2m) \le p(m)$ | `ParityBias.remark_10_2` |
| **Conjecture 10.1 (Part 1, 式 10.1)** | (BW) | すべての偶数 $n > 6$ に対し $q_{od}^{eu}(n) > q_{ed}^{ou}(n)$ | `ParityBias.conjecture_10_1` |
| **Conjecture 10.1 (Part 2)** | (A) | すべての奇数 $n > 15$ に対し $q_{ed}^{ou}(n) > q_{od}^{eu}(n)$ | `ParityBias.conjecture_10_1_part2` |
| **Conjecture 10.3 (Part 1)** | (A) | すべての偶数 $n \ge 2$ に対し $q_{eu}^{od}(n) > 5\,q_{od}^{eu}(n)$ | `ParityBias.conjecture_10_3_part1` |
| **Conjecture 10.3 (Part 2)** | (BW) | $n = 23$ およびすべての $n \ge 25$ に対し $p_{ou}^{ed}(n) > 2\,p_{ed}^{ou}(n)$ | `ParityBias.conjecture_10_3_part2` |

### 各証明の概要

1. **Conjecture 10.1 Part 1 & Remark 10.2**（`ParityBias/Conjecture10_1.lean`）
   - 階段引き算と長さ保存の明示的単射 $\Psi : Q_{ed}^{ou,(\mathrm{BW})}(2m) \hookrightarrow P(m)$ により $q_{ed}^{ou}(2m) \le p(m)$ を証明。
   - $P(m) \hookrightarrow Q_{od}^{eu,(\mathrm{BW})}(2m)$（各パーツの 2 倍）と明示的証人 $(2m-3, 3)$ により $p(m) < q_{od}^{eu}(2m)$（$m \ge 4$）を得て結論。

2. **Conjecture 10.1 Part 2**（`ParityBias/Conjecture10_1_Part2.lean`, `ParityBias/Conjecture10_1_Part2_Cert.lean`）
   - $n = 2m + 1$ に対し、ストリップ空間間の明示的単射 $\varphi_{\mathrm{main}} : O(m) \setminus \mathrm{Bad}(m) \hookrightarrow E(m) \setminus \mathrm{Unused}(m)$ を構成し、$q_{od}^{eu,(\mathrm{A})}(2m+1) + |\mathrm{Unused}(m)| \le q_{ed}^{ou,(\mathrm{A})}(2m+1) + |\mathrm{Bad}(m)|$ に帰着。
   - $m \ge 188$：無限ギャップフリー・タイリング（$d = (s), (s,1), (s,2,1), (s,3,2), (s,3,2,1)$）、2 つの直接構成、8 つの鳩の巣ギャップ引き算クラスからなる明示的単射 $\Phi_m : \mathrm{Bad}(m) \hookrightarrow \mathrm{Unused}(m)$（明示的左逆写像付き）と長さ 6 の証人 $d = (q, 5, 4, 3, 2, 1)$ により $|\mathrm{Bad}(m)| < |\mathrm{Unused}(m)|$ を証明。
   - $8 \le m \le 187$：二分木テーブルに基づくカーネル検証済み DP 証明書により直接検証。

3. **Conjecture 10.3 Part 1**（`ParityBias/Conjecture10_3_1.lean`）
   - 偶数 $n = 2m$ に対し、まず $q_{od}^{eu,(\mathrm{A})}(2m) + p(m) \le q_{eu}^{od,(\mathrm{A})}(2m)$ を明示的単射で証明し、$4\,q_{od}^{eu,(\mathrm{A})}(2m) < p(m)$ へ帰着。
   - $m \ge 22$：長さ・剰余類で分離された 4 コピーの明示的単射（合計 $4$ 倍）＋証人により $4\,q_{od}^{eu,(\mathrm{A})}(2m) < p(m)$ を証明。
   - $1 \le m \le 21$：検証済み高速分割数計算により直接確認。

4. **Conjecture 10.3 Part 2**（`ParityBias/Conjecture10_3_2.lean`, `ParityBias/Conjecture10_3_2_Cert.lean`）
   - 階段全単射により $p_{ou}^{ed,(\mathrm{BW})}(n)$ と $p_{ed}^{ou,(\mathrm{BW})}(n)$ を奇数分割数 $p_o^{(\ge s)}, q_o^{(\ge s)}$ の厳密な和として表し、$s \ge 2$ の全項を 3 行の木展開補題で一挙に相殺。
   - $n \ge 820$：残余 $R(n) = q_o(n) + 2q_o(n-1) + 2q_o(n-2) + 2q_o(n-3)$ を、長パーツ用の 3-to-1 シフト単射と短パーツ用の 7 層鳩の巣ギャップ引き算単射により $\sum_{s=2}^{11} p_o(n - c_s)$ へ厳密に埋め込む。
   - $n \in \{23, 25, \dots, 819\}$：検証済み DP 証明書により直接確認。

### ファイル構成と検証方法

- `ParityBias/Partitions.lean`：分割の定義、重複なし全列挙 `partitions n`、単射による濃度比較補題
- `ParityBias/Conjecture10_1.lean`：`remark_10_2`, `p_lt_q_od_eu`, `conjecture_10_1`
- `ParityBias/Conjecture10_1_Part2_Cert.lean` / `ParityBias/Conjecture10_1_Part2.lean`：`conjecture_10_1_part2`
- `ParityBias/Conjecture10_3_1.lean`：`conjecture_10_3_part1`
- `ParityBias/Conjecture10_3_2_Cert.lean` / `ParityBias/Conjecture10_3_2.lean`：`conjecture_10_3_part2`
- `ParityBias.lean`：全証明モジュールの統合エクスポート
- `Verify.lean`：全主定理の型チェック、`#print axioms` による公理監査、および小値数値照合
- `paper/main.pdf` / `paper/main.tex`：全証明と形式検証の詳細をまとめた論文原稿（20ページ）

```powershell
lake build
lake env lean Verify.lean
```
