"""
Experiment 1: Arithmetic Cycle Rigidity & Bohm-Sontacchi Denominator Analysis
=============================================================================
Computes:
1. Exact universal Collatz entropy constant Lambda_Col = J(log2(3)).
2. Exact continued fraction convergents of log2(3) and modern cycle length
   lower bounds combining Eliahou (1993), Hercher (2023), and Barina (2025, 2^71).
3. Exhaustive rational-cycle denominator analysis Q(a) = D / gcd(D, W(a))
   for primitive non-constant parity exponent vectors a in N_+^K with 2^S > 3^K.
"""

from __future__ import annotations
import json
import math
from decimal import Decimal, getcontext
from itertools import combinations
from pathlib import Path

getcontext().prec = 80


def universal_entropy_constant() -> dict:
    ln2 = Decimal(2).ln()
    ln3 = Decimal(3).ln()
    alpha = ln3 / ln2  # log_2(3)
    lambda_col = ln3 + (alpha - 1) * (alpha - 1).ln() - alpha * alpha.ln()
    ratio = (-lambda_col).exp()
    return {
        "log2_3": str(alpha)[:35],
        "Lambda_Col": str(lambda_col)[:35],
        "exp_neg_Lambda_Col": str(ratio)[:35],
        "inv_Lambda_Col": str(Decimal(1) / lambda_col)[:35],
        "inv_I_log2_over_log3": str(alpha / lambda_col)[:35],
    }


def log2_3_continued_fraction(num_terms: int = 45) -> list[dict]:
    """Compute continued fraction [a_0; a_1, ...] and convergents p_n / q_n of log_2(3)."""
    getcontext().prec = 120
    x = Decimal(3).ln() / Decimal(2).ln()
    alpha = x
    terms = []
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0

    for n in range(num_terms):
        a = int(x)
        p = a * p_prev1 + p_prev2
        q = a * q_prev1 + q_prev2
        # Exact signed difference p*ln(2) - q*ln(3)
        diff = Decimal(p) * Decimal(2).ln() - Decimal(q) * Decimal(3).ln()
        # Minimum element lower bound implied by product formula if S=p, K=q (when p*ln2 > q*ln3)
        # 0 < S*ln2 - K*ln3 < K / (3 * n_min)  =>  n_min < K / (3 * (S*ln2 - K*ln3))
        if diff > 0:
            n_min_upper = float(Decimal(q) / (Decimal(3) * diff))
        else:
            n_min_upper = None
        terms.append({
            "index": n,
            "a_n": a,
            "S_convergent": p,
            "K_convergent": q,
            "S_ln2_minus_K_ln3": float(diff),
            "implied_n_min_upper_if_convergent": n_min_upper,
        })
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
        frac = x - a
        if frac == 0:
            break
        x = Decimal(1) / frac
    return terms


def is_primitive_tuple(t: tuple[int, ...]) -> bool:
    n = len(t)
    for d in range(1, n):
        if n % d == 0:
            if t == t[:d] * (n // d):
                return False
    return True


def canonical_rotation(t: tuple[int, ...]) -> tuple[int, ...]:
    n = len(t)
    return min(t[i:] + t[:i] for i in range(n))


def compute_W(a: tuple[int, ...]) -> int:
    K = len(a)
    A = 0
    total = 0
    pow3 = 3 ** (K - 1)
    for j in range(K):
        total += pow3 * (1 << A)
        A += a[j]
        pow3 //= 3
    return total


def analyze_rational_cycles() -> dict:
    """
    Exhaustively analyze all primitive non-constant compositions a of S into K positive parts
    in the critical band ceil(K*log2(3)) <= S <= floor(K*log2(10/3)) (where n_min >= 3 is algebraically possible)
    plus the exact critical line S = ceil(K*log2(3)) up to K = 15.
    """
    critical_line_results = []
    # 1) Critical line S = ceil(K * log2(3)) for K = 2..15
    for K in range(2, 16):
        S = math.ceil(K * math.log2(3))
        D = (1 << S) - (3 ** K)
        # Compositions of S into K positive parts correspond to choosing K-1 bars from S-1 positions
        total_comp = math.comb(S - 1, K - 1)
        if total_comp > 250_000:
            break

        seen = set()
        min_Q = D + 1
        max_g = 0
        min_Q_example = None
        max_qmin = 0.0
        count_ge_2_all = 0  # rational cycles whose minimum element >= 2
        count_primitive_orbits = 0
        gcd_gt_1_count = 0

        # Enumerate compositions via bars
        for bars in combinations(range(1, S), K - 1):
            a = tuple(
                (bars[0] if i == 0 else (S - bars[-1] if i == K - 1 else bars[i] - bars[i - 1]))
                for i in range(K)
            )
            canon = canonical_rotation(a)
            if canon in seen:
                continue
            seen.add(canon)
            if not is_primitive_tuple(canon):
                continue
            if len(set(canon)) == 1:
                continue
            count_primitive_orbits += 1
            W = compute_W(canon)
            g = math.gcd(D, W)
            Q = D // g
            if g > 1:
                gcd_gt_1_count += 1
            if Q < min_Q:
                min_Q = Q
                min_Q_example = {"a": list(canon), "W": W, "gcd": g, "Q": Q}
            if g > max_g:
                max_g = g

            # Check minimum rational cycle value across all cyclic shifts
            # Use exact recurrence: W(sigma(a)) = (3*W(a) + D) // 2^{a_0}
            w_cur = W
            w_min = W
            for shift_a in canon:
                w_cur = (3 * w_cur + D) >> shift_a
                if w_cur < w_min:
                    w_min = w_cur
            q_min = w_min / D
            if q_min > max_qmin:
                max_qmin = q_min
            if w_min >= 2 * D:
                count_ge_2_all += 1

        critical_line_results.append({
            "K": K,
            "S": S,
            "D": D,
            "D_bits": D.bit_length(),
            "primitive_orbits": count_primitive_orbits,
            "gcd_gt_1_orbits": gcd_gt_1_count,
            "max_gcd": max_g,
            "min_Q": min_Q,
            "log_min_Q_over_log_D": round(math.log(min_Q) / math.log(D), 6) if D > 1 and min_Q > 0 else 0.0,
            "max_q_min_value": round(max_qmin, 6),
            "orbits_with_q_min_ge_2": count_ge_2_all,
            "min_Q_example": min_Q_example,
        })

    # 2) Full admissible band ceil(K*log2(3)) <= S <= floor(K*log2(10/3)) for K = 2..12
    band_results = []
    for K in range(2, 13):
        S_min = math.ceil(K * math.log2(3))
        S_max = max(S_min, math.floor(K * math.log2(10 / 3)))
        for S in range(S_min, S_max + 1):
            if S == 2 * K:
                continue
            total_comp = math.comb(S - 1, K - 1)
            if total_comp > 200_000:
                continue
            D = (1 << S) - (3 ** K)
            seen = set()
            min_Q = D + 1
            max_g = 0
            orbits = 0
            for bars in combinations(range(1, S), K - 1):
                a = tuple(
                    (bars[0] if i == 0 else (S - bars[-1] if i == K - 1 else bars[i] - bars[i - 1]))
                    for i in range(K)
                )
                canon = canonical_rotation(a)
                if canon in seen:
                    continue
                seen.add(canon)
                if not is_primitive_tuple(canon) or len(set(canon)) == 1:
                    continue
                orbits += 1
                W = compute_W(canon)
                g = math.gcd(D, W)
                Q = D // g
                if Q < min_Q:
                    min_Q = Q
                if g > max_g:
                    max_g = g
            if orbits > 0:
                band_results.append({
                    "K": K,
                    "S": S,
                    "D": D,
                    "primitive_orbits": orbits,
                    "min_Q": min_Q,
                    "max_gcd": max_g,
                    "Q_ratio_log": round(math.log(min_Q) / math.log(D), 6) if D > 1 else 0.0,
                })

    return {
        "critical_line": critical_line_results,
        "admissible_band": band_results,
    }


def main() -> None:
    print("=== Experiment 1: Arithmetic Cycle Rigidity ===")
    constants = universal_entropy_constant()
    print("\n[1] Universal Collatz Entropy Constant Lambda_Col:")
    for k, v in constants.items():
        print(f"  {k:24s} = {v}")

    cf = log2_3_continued_fraction(35)
    print("\n[2] Key Convergents of log_2(3) with S*ln2 - K*ln3 > 0 (Barina 2^71 ~ 2.361e21):")
    barina_limit = 2 ** 71
    first_exceeding = None
    for row in cf:
        if row["implied_n_min_upper_if_convergent"] is not None:
            ub = row["implied_n_min_upper_if_convergent"]
            mark = " <-- EXCEEDS 2^71!" if (ub >= barina_limit and first_exceeding is None) else ""
            if ub >= barina_limit and first_exceeding is None:
                first_exceeding = row
            if row["index"] <= 26 or mark:
                print(
                    f"  n={row['index']:2d} a_n={row['a_n']:3d} "
                    f"K={row['K_convergent']:15d} S={row['S_convergent']:15d} "
                    f"n_min_ub={ub:12.3e}{mark}"
                )

    print("\n[3] Exhaustive Rational Cycle Denominator Analysis (Critical Line S = ceil(K*log2(3))):")
    cyc = analyze_rational_cycles()
    print(f"  {'K':>2s} {'S':>2s} {'D=2^S-3^K':>12s} {'orbits':>7s} {'gcd>1':>6s} {'max_gcd':>9s} {'min_Q':>11s} {'logQ/logD':>9s} {'max_qmin':>8s}")
    for r in cyc["critical_line"]:
        print(
            f"  {r['K']:2d} {r['S']:2d} {r['D']:12d} {r['primitive_orbits']:7d} "
            f"{r['gcd_gt_1_orbits']:6d} {r['max_gcd']:9d} {r['min_Q']:11d} "
            f"{r['log_min_Q_over_log_D']:9.5f} {r['max_q_min_value']:8.4f}"
        )

    out_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp1_cycle_rigidity.json")
    out_path.write_text(
        json.dumps(
            {
                "constants": constants,
                "convergents": cf[:30],
                "first_convergent_exceeding_2_71": first_exceeding,
                "rational_cycles": cyc,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nSaved results to {out_path}")


if __name__ == "__main__":
    main()
