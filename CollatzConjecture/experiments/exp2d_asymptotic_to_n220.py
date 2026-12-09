"""
Experiment 2D: Exact Asymptotic Decay Rate of |hat{mu}_n(2^k)| up to n = 220
============================================================================
Determines to 4+ significant digits the asymptotic decay rate:
    c* := lim_{n -> infty} -(1/n) * log max_k |hat{mu}_n(2^k)|
and the precise scaling of k*(n) and polynomial prefactor n^{-d},
testing the exact hypothesis c* == Lambda_Col = J(log2(3)) = 0.05497947281...

Also verifies numerical stability by running with two independent guard widths
(guard = 70 and guard = 90) and checking that the relative discrepancy stays < 1e-8.
"""

from __future__ import annotations
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.signal import lfilter

from exp2c_power2_exact_to_n70 import full_spectrum_up_to, compute_phases_window


def propagate(n_seed: int, F_seed: np.ndarray, n_target: int, guard: int) -> list[dict]:
    L_seed = len(F_seed)
    W_init = guard * (n_target - n_seed) + 120
    K_init = int(math.ceil(n_target * math.log2(3))) + 40
    assert W_init + K_init + 10 < L_seed // 2, f"Need larger n_seed: W+K={W_init+K_init} vs L/2={L_seed//2}"

    u_left = -W_init
    u_right = K_init
    F_win = np.concatenate([F_seed[L_seed - W_init :], F_seed[: K_init + 1]]).copy()

    b_coef = np.array([0.5], dtype=np.float64)
    a_coef = np.array([1.0, -0.5], dtype=np.float64)

    rows = []
    prev_M = None
    for n in range(n_seed + 1, n_target + 1):
        phases = compute_phases_window(n, u_left, u_right)
        g_win = phases * F_win
        z = lfilter(b_coef, a_coef, g_win)
        F_win = z[guard - 1 : -1].copy()
        u_left += guard

        zero_idx = -u_left
        k_max_search = min(u_right, int(math.ceil(n * math.log2(3))) + 15)
        amps_pos = np.abs(F_win[zero_idx : zero_idx + k_max_search + 1])
        k_star = int(np.argmax(amps_pos))
        M_val = float(amps_pos[k_star])
        # Also record |F_n(k)| at k = floor(n * log2(3)) - 6
        k_ref = int(math.floor(n * math.log2(3))) - 6
        M_ref = float(amps_pos[k_ref]) if 0 <= k_ref <= k_max_search else None

        inst_decay = -math.log(M_val / prev_M) if prev_M is not None else None
        prev_M = M_val
        rows.append({
            "n": n,
            "M_pow2": M_val,
            "k_star": k_star,
            "n_log2_3_minus_k": n * math.log2(3) - k_star,
            "neg_log_M_over_n": -math.log(M_val) / n,
            "inst_decay": inst_decay,
            "M_at_floor_nlog23_minus_6": M_ref,
        })
    return rows


def main() -> None:
    t0 = time.perf_counter()
    n_seed = 13  # L_13 = 1,062,882 -> L/2 = 531,441 (plenty for guard=90, n_target=220 -> W~18,750)
    n_target = 220
    print(f"=== Experiment 2D: Exact Windowed Propagation to n = {n_target} ===")
    F_seed = full_spectrum_up_to(n_seed)
    print(f"Seeded exact full spectrum at n={n_seed} (L={len(F_seed):,}) in {time.perf_counter()-t0:.2f}s")

    t1 = time.perf_counter()
    rows_70 = propagate(n_seed, F_seed, n_target, guard=70)
    print(f"Propagated guard=70 to n={n_target} in {time.perf_counter()-t1:.2f}s")
    t2 = time.perf_counter()
    rows_90 = propagate(n_seed, F_seed, n_target, guard=90)
    print(f"Propagated guard=90 to n={n_target} in {time.perf_counter()-t2:.2f}s")

    # Stability check
    max_rel_err = 0.0
    for r1, r2 in zip(rows_70, rows_90):
        rel = abs(r1["M_pow2"] - r2["M_pow2"]) / max(r1["M_pow2"], 1e-300)
        if rel > max_rel_err:
            max_rel_err = rel
    print(f"\n[1] Guard=70 vs Guard=90 max relative error across n=14..{n_target}: {max_rel_err:.3e}")

    lambda_col = math.log(3) + (math.log2(3) - 1) * math.log(math.log2(3) - 1) - math.log2(3) * math.log(math.log2(3))
    print(f"\n[2] Trajectory of M_pow2(n) vs Lambda_Col = {lambda_col:.10f}:")
    print(f"  {'n':>3s} {'M_pow2(n)':>13s} {'inst_decay':>11s} {'-ln(M)/n':>11s} {'k*':>4s} {'n*lg3-k*':>9s} {'local_slope_20':>14s}")
    by_n = {r["n"]: r for r in rows_90}
    for r in rows_90:
        n = r["n"]
        if n in (15, 20, 30, 40, 50, 60, 80, 100, 120, 140, 160, 180, 200, 210, 220):
            loc_s = (
                -(math.log(r["M_pow2"]) - math.log(by_n[n - 20]["M_pow2"])) / 20.0
                if (n - 20) in by_n
                else float("nan")
            )
            inst = f"{r['inst_decay']:.6f}" if r["inst_decay"] is not None else "   ---   "
            print(
                f"  {n:3d} {r['M_pow2']:13.6e} {inst:>11s} {r['neg_log_M_over_n']:11.6f} "
                f"{r['k_star']:4d} {r['n_log2_3_minus_k']:9.4f} {loc_s:14.7f}"
            )

    # Multi-window fits: log M(n) = a - c*n - d*log(n)
    fits = {}
    for n_lo, n_hi in [(60, 120), (100, 160), (140, 200), (160, 220), (120, 220)]:
        sub = [r for r in rows_90 if n_lo <= r["n"] <= n_hi]
        ns = np.array([r["n"] for r in sub], dtype=np.float64)
        logM = np.array([math.log(r["M_pow2"]) for r in sub], dtype=np.float64)
        gaps = np.array([r["n_log2_3_minus_k"] for r in sub], dtype=np.float64)

        X = np.column_stack([np.ones_like(ns), -ns, -np.log(ns)])
        coef, _, _, _ = np.linalg.lstsq(X, logM, rcond=None)
        rss = float(np.sum((logM - X @ coef) ** 2))
        # Also fit pure exp
        p1 = np.polyfit(ns, logM, 1)
        # Also test stretched exp log M = a - c * n^theta
        best_th, best_rss_th = None, 1e99
        for idx_t in range(40, 111):
            th = idx_t / 100.0
            pth = np.polyfit(ns ** th, logM, 1)
            rth = float(np.sum((logM - np.polyval(pth, ns ** th)) ** 2))
            if rth < best_rss_th:
                best_rss_th = rth
                best_th = th
        # Also test gap vs log(n)
        pgap = np.polyfit(np.log(ns), gaps, 1)
        fits[f"n={n_lo}..{n_hi}"] = {
            "exp_plus_poly": {
                "a": float(coef[0]),
                "c_exp": float(coef[1]),
                "c_minus_Lambda_Col": float(coef[1] - lambda_col),
                "d_poly": float(coef[2]),
                "rss": rss,
            },
            "pure_exp_c": float(-p1[0]),
            "best_stretched_theta": best_th,
            "best_stretched_rss": best_rss_th,
            "gap_mean": float(np.mean(gaps)),
            "gap_vs_log_n_slope": float(pgap[0]),
        }

    print("\n[3] Rolling Asymptotic Fits (testing c_exp -> Lambda_Col = 0.05497947...):")
    print(json.dumps(fits, indent=2))

    out_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp2d_asymptotic_to_n220.json")
    out_path.write_text(
        json.dumps(
            {
                "Lambda_Col": lambda_col,
                "max_rel_err_guard70_vs_90": max_rel_err,
                "rolling_fits": fits,
                "rows": rows_90,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
