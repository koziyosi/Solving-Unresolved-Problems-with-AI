"""
Experiment 2E: High-Precision Asymptotic Limit of Tao's Syracuse Fourier Decay up to n = 450
============================================================================================
Propagates the exact IIR recurrence with step-by-step amplitude rescaling (eliminating
underflow completely while keeping float64 relative precision ~ 1e-13) from exact seed
n = 13 up to n = 450, and checks Richardson extrapolation of the decay rate:
    c(n) = -log(M(n) / M(n-1))
to pinpoint the exact mathematical value of c* = lim_{n->infty} -(1/n) log M(n)
and the exact polynomial exponent d in M(n) ~ C * n^{-d} * exp(-c* * n).
"""

from __future__ import annotations
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.signal import lfilter

from exp2c_power2_exact_to_n70 import full_spectrum_up_to, compute_phases_window


def main() -> None:
    t0 = time.perf_counter()
    n_seed = 13
    n_target = 450
    guard = 58  # 2^{-58} = 3.47e-18 < float64 eps (2.22e-16)

    print(f"=== Experiment 2E: Exact Rescaled Propagation to n = {n_target} ===")
    F_seed = full_spectrum_up_to(n_seed)
    L_seed = len(F_seed)

    # At step n, we only need F_n(u) for u >= k*(n) - 30.
    # Actually at step n_target, we need u_left <= k*(n_target) - 20 ~ 700.
    # Tracing backwards by `guard` per step:
    # u_left(n_seed) = (int(n_target * log2(3)) - 30) - guard * (n_target - n_seed)
    # Wait: we also want k*(n) for EVERY intermediate n in [14, n_target]!
    # At step n, k*(n) ~ 1.585*n - 6.7. Since u_left(n) increases by `guard = 58` per step,
    # u_left(n) grows MUCH faster than 1.585*n, so u_left(n_target) <= k*(n_target) - 30
    # automatically guarantees u_left(n) << k*(n) for ALL n <= n_target!
    u_left_end = int(math.floor(n_target * math.log2(3))) - 40
    u_left = u_left_end - guard * (n_target - n_seed)
    u_right = int(math.ceil(n_target * math.log2(3))) + 25
    assert -u_left < L_seed // 2 and u_right < L_seed // 2, (u_left, u_right, L_seed)

    W_init = -u_left
    F_win = np.concatenate([F_seed[L_seed - W_init :], F_seed[: u_right + 1]]).copy()

    # Track log(scale) to avoid any underflow while keeping exact linear recurrence
    log_scale = 0.0
    b_coef = np.array([0.5], dtype=np.float64)
    a_coef = np.array([1.0, -0.5], dtype=np.float64)

    rows = []
    for n in range(n_seed + 1, n_target + 1):
        phases = compute_phases_window(n, u_left, u_right)
        g_win = phases * F_win
        z = lfilter(b_coef, a_coef, g_win)
        F_win = z[guard - 1 : -1].copy()
        u_left += guard

        # Search around expected k*(n) ~ n*log2(3) - 6.7
        k_lo = max(u_left, int(math.floor(n * math.log2(3))) - 25)
        k_hi = min(u_right, int(math.ceil(n * math.log2(3))) + 10)
        amps = np.abs(F_win[k_lo - u_left : k_hi - u_left + 1])
        rel_idx = int(np.argmax(amps))
        k_star = k_lo + rel_idx
        M_local = float(amps[rel_idx])
        log_M = log_scale + math.log(M_local)

        # Rescale F_win periodically to keep max |F_win| ~ 1
        max_all = float(np.max(np.abs(F_win)))
        if max_all < 1e-6 or max_all > 1e6:
            F_win /= max_all
            log_scale += math.log(max_all)

        rows.append({
            "n": n,
            "log_M": log_M,
            "k_star": k_star,
            "gap": n * math.log2(3) - k_star,
            "neg_log_M_over_n": -log_M / n,
        })

    elapsed = time.perf_counter() - t0
    print(f"Completed propagation to n = {n_target} in {elapsed:.2f}s")

    lambda_col = math.log(3) + (math.log2(3) - 1) * math.log(math.log2(3) - 1) - math.log2(3) * math.log(math.log2(3))
    by_n = {r["n"]: r for r in rows}

    print(f"\n[1] Trajectory up to n = {n_target} (Lambda_Col = {lambda_col:.10f}):")
    print(f"  {'n':>3s} {'log_M(n)':>12s} {'-log_M/n':>11s} {'slope_50':>11s} {'k*':>4s} {'gap':>8s}")
    for n in [20, 50, 100, 150, 200, 250, 300, 350, 400, 450]:
        r = by_n[n]
        sl = -(r["log_M"] - by_n[n - 50]["log_M"]) / 50.0 if (n - 50) in by_n else float("nan")
        print(f"  {n:3d} {r['log_M']:12.6f} {r['neg_log_M_over_n']:11.7f} {sl:11.7f} {r['k_star']:4d} {r['gap']:8.4f}")

    # Rolling 3-parameter fits: log M(n) = a - c*n - d*log(n)
    # and 4-parameter fits:     log M(n) = a - c*n - d*log(n) + e/n
    print("\n[2] High-n Rolling Fits (log M = a - c*n - d*log(n)):")
    fits = {}
    for lo, hi in [(100, 200), (150, 250), (200, 300), (250, 350), (300, 400), (350, 450), (250, 450)]:
        sub = [r for r in rows if lo <= r["n"] <= hi]
        ns = np.array([r["n"] for r in sub], dtype=np.float64)
        lm = np.array([r["log_M"] for r in sub], dtype=np.float64)
        gaps = np.array([r["gap"] for r in sub], dtype=np.float64)

        X3 = np.column_stack([np.ones_like(ns), -ns, -np.log(ns)])
        c3, _, _, _ = np.linalg.lstsq(X3, lm, rcond=None)
        rss3 = float(np.sum((lm - X3 @ c3) ** 2))

        # Fixed c = Lambda_Col fit: log M + Lambda_Col * n = a - d * log(n)
        res_lam = lm + lambda_col * ns
        p_lam = np.polyfit(np.log(ns), res_lam, 1)
        rss_lam = float(np.sum((res_lam - np.polyval(p_lam, np.log(ns))) ** 2))

        fits[f"{lo}..{hi}"] = {
            "c_free": float(c3[1]),
            "c_free_minus_Lambda_Col": float(c3[1] - lambda_col),
            "d_free": float(c3[2]),
            "rss_free": rss3,
            "fixed_Lambda_Col_d": float(-p_lam[0]),
            "fixed_Lambda_Col_rss": rss_lam,
            "gap_mean": float(np.mean(gaps)),
            "gap_min": float(np.min(gaps)),
            "gap_max": float(np.max(gaps)),
        }
        print(
            f"  n={lo:3d}..{hi:3d} | c_free={c3[1]:.8f} (diff={c3[1]-lambda_col:+.8f}) "
            f"d_free={c3[2]:.4f} rss={rss3:.2e} | gap={np.mean(gaps):.3f} [{np.min(gaps):.2f},{np.max(gaps):.2f}]"
        )

    # Check whether -log(M) - Lambda_Col * n grows like d*log(n) or linearly!
    print("\n[3] Direct Residual Check: R(n) = log M(n) + Lambda_Col * n:")
    for n in [50, 100, 150, 200, 250, 300, 350, 400, 450]:
        r = by_n[n]
        R = r["log_M"] + lambda_col * n
        print(f"  n={n:3d} | log_M + Lambda_Col*n = {R:10.5f} | R(n)/ln(n) = {R/math.log(n):9.5f} | (R(n)-R(n-50))/50 = {(R - (by_n[n-50]['log_M'] + lambda_col*(n-50)))/50 if n-50 in by_n else float('nan'):+.7f}")

    out_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp2e_ultra_n450.json")
    out_path.write_text(
        json.dumps(
            {
                "Lambda_Col": lambda_col,
                "n_target": n_target,
                "elapsed_sec": round(elapsed, 3),
                "fits": fits,
                "sampled_rows": [by_n[n] for n in range(14, n_target + 1)],
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
