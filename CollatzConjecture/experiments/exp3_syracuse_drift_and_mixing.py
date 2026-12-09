"""
Experiment 3: Pointwise Syracuse Drift, Large Deviation Constants & Mod-32 Burst Mixing
=======================================================================================
Computes:
1. High-precision Lagarias-Weiss (1992) & Syracuse large-deviation constants:
   - gamma_avg = 2 / ln(4/3)
   - gamma_BP (compressed total stopping time critical constant ~ 41.677647)
   - gamma_Syr_inf = r_H * gamma_BP (Syracuse odd-step total stopping time constant)
   - C_stop_comp = 1 / I(ln2 / ln3) (compressed finite stopping time constant)
   - C_Syr_stop = 1 / Lambda_Col (Syracuse finite stopping time constant)
2. Exhaustive sweep over all odd integers 3 <= n <= 2,000,000 (1,000,000 odd seeds):
   - Empirical max of sigma_Syr(n) / ln(n), K_inf(n) / ln(n), ln(M(n)) / ln(n)
   - Path records and stopping-time records
   - Chang (2026, arXiv:2603.25753) mod-32 bit-4 balance at burst exits (n == 1 mod 8)
3. Evaluation on classical giant delay/path record holders up to ~10^12.
"""

from __future__ import annotations
import json
import math
import time
from decimal import Decimal, getcontext
from pathlib import Path

getcontext().prec = 80


def compute_large_deviation_constants() -> dict:
    ln2 = Decimal(2).ln()
    ln3 = Decimal(3).ln()
    ln4_3 = (Decimal(4) / Decimal(3)).ln()

    # Solve I(r) = ln2 - r*ln3 for r in (0.5, ln2/ln3) via Newton's method
    # I(r) = r*ln(2r) + (1-r)*ln(2(1-r))
    # f(r) = r*ln(2r) + (1-r)*ln(2(1-r)) - ln2 + r*ln3
    # f'(r) = ln(r/(1-r)) + ln3 = ln(3r/(1-r))
    r = Decimal("0.609")
    for _ in range(30):
        f = r * (2 * r).ln() + (1 - r) * (2 * (1 - r)).ln() - ln2 + r * ln3
        fp = (3 * r / (1 - r)).ln()
        r -= f / fp

    gamma_bp = Decimal(1) / (ln2 - r * ln3)
    gamma_syr_inf = r * gamma_bp
    gamma_avg_comp = Decimal(2) / ln4_3
    gamma_avg_syr = Decimal(1) / (2 * ln2 - ln3)  # expected drift per odd step = 2*ln2 - ln3 = ln(4/3)

    # Finite stopping time critical rate: Lambda_Col = J(log2(3))
    alpha = ln3 / ln2
    lambda_col = ln3 + (alpha - 1) * (alpha - 1).ln() - alpha * alpha.ln()
    c_syr_stop = Decimal(1) / lambda_col
    c_comp_stop = alpha / lambda_col  # = 1 / I(ln2 / ln3)

    # Wait: in the random walk model for first-passage time sigma(n) = inf{k: T^k(n) < n},
    # staying >= n for k steps has probability ~ exp(-k * I(ln2/ln3)).
    # For odd integers n <= X, there are ~ X/2 seeds, so max sigma_Syr(n) ~ ln(X) / Lambda_Col.
    return {
        "r_H": str(r)[:30],
        "gamma_BP_compressed": str(gamma_bp)[:30],
        "gamma_Syr_total_inf": str(gamma_syr_inf)[:30],
        "gamma_avg_compressed": str(gamma_avg_comp)[:30],
        "gamma_avg_Syr_total": str(gamma_avg_syr)[:30],
        "Lambda_Col_J_log2_3": str(lambda_col)[:30],
        "C_Syr_finite_stop": str(c_syr_stop)[:30],
        "C_comp_finite_stop": str(c_comp_stop)[:30],
    }


def analyze_single_orbit(n0: int) -> dict:
    """Full Syracuse orbit metrics for a single odd integer n0 >= 3."""
    n = n0
    steps = 0
    total_a = 0
    first_drop_step = None
    first_drop_a = None
    max_val = n0

    # Burst exit mod-32 stats (Chang 2026):
    # A rising burst is consecutive a_j == 1 (i.e., n_j == 3 mod 4).
    # Exiting a rising burst (a_j >= 2 after >= 1 consecutive a==1) or any n == 1 mod 8 step:
    prev_was_burst = False
    burst_exit_mod8_1_bit4_0 = 0  # n == 1 or 9 (mod 32)
    burst_exit_mod8_1_bit4_1 = 0  # n == 17 or 25 (mod 32)
    all_mod8_1_bit4_0 = 0
    all_mod8_1_bit4_1 = 0

    while n != 1:
        if (n & 7) == 1:
            if (n & 16) == 0:
                all_mod8_1_bit4_0 += 1
            else:
                all_mod8_1_bit4_1 += 1
        m = 3 * n + 1
        # 2-adic valuation via bit trick
        a = (m & -m).bit_length() - 1
        n_next = m >> a
        steps += 1
        total_a += a
        if n_next > max_val:
            max_val = n_next
        if first_drop_step is None and n_next < n0:
            first_drop_step = steps
            first_drop_a = total_a
        if a == 1:
            prev_was_burst = True
        else:
            if prev_was_burst and (n_next & 7) == 1:
                if (n_next & 16) == 0:
                    burst_exit_mod8_1_bit4_0 += 1
                else:
                    burst_exit_mod8_1_bit4_1 += 1
            prev_was_burst = False
        n = n_next

    ln_n0 = math.log(n0)
    return {
        "n": n0,
        "sigma_Syr": first_drop_step,
        "sigma_Syr_over_ln_n": first_drop_step / ln_n0,
        "K_inf_Syr": steps,
        "K_inf_over_ln_n": steps / ln_n0,
        "compressed_total_steps": total_a,
        "compressed_over_ln_n": total_a / ln_n0,
        "max_odd_val": max_val,
        "ln_max_over_ln_n": math.log(max_val) / ln_n0,
        "first_drop_mean_a": first_drop_a / first_drop_step,
        "burst_exit_bit4_0": burst_exit_mod8_1_bit4_0,
        "burst_exit_bit4_1": burst_exit_mod8_1_bit4_1,
        "all_mod8_1_bit4_0": all_mod8_1_bit4_0,
        "all_mod8_1_bit4_1": all_mod8_1_bit4_1,
    }


def sweep_odd_integers(limit: int = 2_000_000) -> dict:
    """Sweep all odd 3 <= n <= limit with memoized total stopping time & direct finite stopping time."""
    t0 = time.perf_counter()
    # Memoization array for K_inf (odd steps to 1) and total_a (compressed steps to 1) for odd n <= limit
    size = (limit >> 1) + 1
    memo_k = [0] * size
    memo_a = [0] * size

    max_sigma_ratio = (0.0, 0, 0)  # (ratio, n, sigma_Syr)
    max_sigma_raw = (0, 0)         # (sigma_Syr, n)
    max_kinf_ratio = (0.0, 0, 0)   # (ratio, n, K_inf)
    max_comp_ratio = (0.0, 0, 0)   # (ratio, n, compressed_steps)
    max_excursion_exp = (0.0, 0, 0)  # (ln(M)/ln(n), n, M)
    max_sigma_ratio_ge_1000 = (0.0, 0, 0)

    # Track worst-case mod-32 bit-4 bias on long orbits (K_inf >= 100)
    total_b0 = 0
    total_b1 = 0
    max_burst_imbalance = (0.0, 0, 0, 0)

    # Scale buckets (powers of 10) for scaling behavior of max ratios
    buckets = {}
    for exp_p in range(2, 7):
        buckets[10 ** exp_p] = {
            "max_sigma_over_ln": 0.0,
            "max_sigma_n": 0,
            "max_Kinf_over_ln": 0.0,
            "max_Kinf_n": 0,
            "max_comp_over_ln": 0.0,
            "max_exc_exp": 0.0,
            "max_exc_n": 0,
        }

    # Exact scan
    for n0 in range(3, limit + 1, 2):
        # 1) Finite stopping time + peak + memoized total stopping time
        n = n0
        steps = 0
        tot_a = 0
        first_drop = 0
        peak = n0
        path_nodes = []

        while n != 1:
            if n < n0 and first_drop == 0:
                first_drop = steps
            if n <= limit:
                idx = n >> 1
                mk = memo_k[idx]
                if mk != 0 and first_drop != 0:
                    # Wait: peak could still exceed peak if n < n0? Usually not if n < n0,
                    # except we want exact peak only for record candidates; let's note that if n < n0
                    # its sub-orbit max might exceed peak only rarely, so for exact peak tracking
                    # we only short-circuit K_inf / total_a after tracking peak on small n or track peak memo!
                    pass
            # Let's memoize K_inf, total_a, AND peak_memo so all 3 are 100% exact!
            break

    # Cleaner implementation with exact 3-array memoization (K_inf, total_a, peak)
    memo_k = [0] * size
    memo_a = [0] * size
    memo_peak = [0] * size
    memo_peak[0] = 1  # n = 1

    for n0 in range(3, limit + 1, 2):
        n = n0
        steps = 0
        first_drop = 0
        trail = []

        while n != 1:
            if n < n0 and first_drop == 0:
                first_drop = steps
            if n <= limit:
                idx = n >> 1
                if memo_k[idx] != 0 and first_drop != 0:
                    rem_k = memo_k[idx]
                    rem_a = memo_a[idx]
                    rem_peak = memo_peak[idx]
                    break
            m = 3 * n + 1
            a = (m & -m).bit_length() - 1
            trail.append((n, a))
            n = m >> a
            steps += 1
        else:
            rem_k = 0
            rem_a = 0
            rem_peak = 1
            if first_drop == 0:
                first_drop = steps

        # Backfill memo
        cur_k = rem_k
        cur_a = rem_a
        cur_peak = rem_peak
        for node, a in reversed(trail):
            cur_k += 1
            cur_a += a
            if node > cur_peak:
                cur_peak = node
            if node <= limit:
                idx = node >> 1
                if memo_k[idx] == 0:
                    memo_k[idx] = cur_k
                    memo_a[idx] = cur_a
                    memo_peak[idx] = cur_peak

        idx0 = n0 >> 1
        k_inf = memo_k[idx0]
        comp_inf = memo_a[idx0]
        peak = memo_peak[idx0]
        ln_n = math.log(n0)
        s_rat = first_drop / ln_n
        k_rat = k_inf / ln_n
        c_rat = comp_inf / ln_n
        e_exp = math.log(peak) / ln_n

        if s_rat > max_sigma_ratio[0]:
            max_sigma_ratio = (s_rat, n0, first_drop)
        if n0 >= 1000 and s_rat > max_sigma_ratio_ge_1000[0]:
            max_sigma_ratio_ge_1000 = (s_rat, n0, first_drop)
        if first_drop > max_sigma_raw[0]:
            max_sigma_raw = (first_drop, n0)
        if k_rat > max_kinf_ratio[0]:
            max_kinf_ratio = (k_rat, n0, k_inf)
        if c_rat > max_comp_ratio[0]:
            max_comp_ratio = (c_rat, n0, comp_inf)
        if e_exp > max_excursion_exp[0]:
            max_excursion_exp = (e_exp, n0, peak)

        # Update decade bucket (10^(p-1) < n <= 10^p)
        for b_lim, b_dict in buckets.items():
            if n0 <= b_lim and n0 > b_lim // 10:
                if s_rat > b_dict["max_sigma_over_ln"]:
                    b_dict["max_sigma_over_ln"] = round(s_rat, 6)
                    b_dict["max_sigma_n"] = n0
                if k_rat > b_dict["max_Kinf_over_ln"]:
                    b_dict["max_Kinf_over_ln"] = round(k_rat, 6)
                    b_dict["max_Kinf_n"] = n0
                if c_rat > b_dict["max_comp_over_ln"]:
                    b_dict["max_comp_over_ln"] = round(c_rat, 6)
                if e_exp > b_dict["max_exc_exp"]:
                    b_dict["max_exc_exp"] = round(e_exp, 6)
                    b_dict["max_exc_n"] = n0
                break

    # Detailed mod-32 burst-exit mixing check on top-delay seeds & sample of 10,000 long orbits
    long_seeds = []
    for n0 in range(1001, limit + 1, 2):
        if memo_k[n0 >> 1] >= 160:
            long_seeds.append(n0)
    # Sample evenly up to 5000 long orbits
    step = max(1, len(long_seeds) // 5000)
    sampled = long_seeds[::step]
    for n0 in sampled:
        info = analyze_single_orbit(n0)
        b0 = info["burst_exit_bit4_0"]
        b1 = info["burst_exit_bit4_1"]
        total_b0 += b0
        total_b1 += b1
        if b0 + b1 >= 15:
            imb = abs(b0 - b1) / (b0 + b1)
            if imb > max_burst_imbalance[0]:
                max_burst_imbalance = (imb, n0, b0, b1)

    elapsed = time.perf_counter() - t0
    return {
        "limit": limit,
        "odd_seeds_checked": (limit - 1) // 2,
        "elapsed_sec": round(elapsed, 3),
        "max_sigma_Syr_over_ln_n": {"ratio": round(max_sigma_ratio[0], 6), "n": max_sigma_ratio[1], "sigma_Syr": max_sigma_ratio[2]},
        "max_sigma_Syr_over_ln_n_ge_1000": {"ratio": round(max_sigma_ratio_ge_1000[0], 6), "n": max_sigma_ratio_ge_1000[1], "sigma_Syr": max_sigma_ratio_ge_1000[2]},
        "max_sigma_Syr_raw": {"sigma_Syr": max_sigma_raw[0], "n": max_sigma_raw[1]},
        "max_K_inf_over_ln_n": {"ratio": round(max_kinf_ratio[0], 6), "n": max_kinf_ratio[1], "K_inf": max_kinf_ratio[2]},
        "max_compressed_total_over_ln_n": {"ratio": round(max_comp_ratio[0], 6), "n": max_comp_ratio[1], "comp_steps": max_comp_ratio[2]},
        "max_excursion_lnM_over_ln_n": {"exp": round(max_excursion_exp[0], 6), "n": max_excursion_exp[1], "peak": max_excursion_exp[2]},
        "decade_buckets": {str(k): v for k, v in buckets.items()},
        "burst_exit_mod32_stats": {
            "long_orbits_found_Kinf_ge_160": len(long_seeds),
            "long_orbits_sampled": len(sampled),
            "total_bit4_0_count": total_b0,
            "total_bit4_1_count": total_b1,
            "empirical_bit4_0_fraction": round(total_b0 / (total_b0 + total_b1), 6) if (total_b0 + total_b1) else None,
            "max_single_orbit_imbalance_ge15": {
                "imbalance": round(max_burst_imbalance[0], 4),
                "n": max_burst_imbalance[1],
                "bit4_0": max_burst_imbalance[2],
                "bit4_1": max_burst_imbalance[3],
            },
        },
    }


def main() -> None:
    print("=== Experiment 3: Pointwise Syracuse Drift, Large Deviations & Mod-32 Mixing ===")
    consts = compute_large_deviation_constants()
    print("\n[1] Theoretical Large-Deviation Constants:")
    for k, v in consts.items():
        print(f"  {k:26s} = {v}")

    print("\n[2] Exhaustive Odd Integer Sweep up to 2,000,000...")
    sweep = sweep_odd_integers(2_000_000)
    print(f"  Completed {sweep['odd_seeds_checked']:,} odd seeds in {sweep['elapsed_sec']}s")
    print(f"  max sigma_Syr/ln(n) (all):     {sweep['max_sigma_Syr_over_ln_n']}")
    print(f"  max sigma_Syr/ln(n) (n>=1000): {sweep['max_sigma_Syr_over_ln_n_ge_1000']}")
    print(f"  max K_inf/ln(n):               {sweep['max_K_inf_over_ln_n']}")
    print(f"  max comp_total/ln(n):          {sweep['max_compressed_total_over_ln_n']}")
    print(f"  max ln(M)/ln(n):               {sweep['max_excursion_lnM_over_ln_n']}")
    print(f"  mod-32 burst exit balance:     {sweep['burst_exit_mod32_stats']}")

    # Classical famous record holders (odd seeds)
    record_seeds = [
        27,
        703,
        26623,
        77031,
        837799,
        63728127,
        670617279,
        9780657631,       # adjacent odd near record
        75128138247,
        989345275647,
        7887663552367,
        80867137596217,
        1980976057694848447,  # huge known path record (Oliveira e Silva)
    ]
    print("\n[3] Famous High-Delay / High-Excursion Odd Record Seeds:")
    record_results = []
    for s in record_seeds:
        if s % 2 == 0:
            s += 1
        info = analyze_single_orbit(s)
        record_results.append(info)
        print(
            f"  n={info['n']:20d} sigma/ln={info['sigma_Syr_over_ln_n']:7.4f} "
            f"Kinf/ln={info['K_inf_over_ln_n']:7.4f} comp/ln={info['compressed_over_ln_n']:7.4f} "
            f"lnM/lnn={info['ln_max_over_ln_n']:6.4f} b4=({info['burst_exit_bit4_0']},{info['burst_exit_bit4_1']})"
        )

    out_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp3_syracuse_drift_and_mixing.json")
    out_path.write_text(
        json.dumps(
            {
                "theoretical_constants": consts,
                "sweep_2M": sweep,
                "famous_records": record_results,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nSaved results to {out_path}")


if __name__ == "__main__":
    main()
