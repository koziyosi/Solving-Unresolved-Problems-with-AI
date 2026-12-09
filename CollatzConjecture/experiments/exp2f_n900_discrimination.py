"""
Experiment 2F: Precision Discrimination Test up to n = 900
========================================================
Distinguishes cleanly between:
  Hypothesis A: c* == Lambda_Col = 0.05497947281... (with polynomial prefactor n^{-3/2} or n^{-d})
  Hypothesis B: c* > Lambda_Col (strictly larger exponential decay rate due to phase oscillation).

Runs exact rescaled windowed propagation from n_seed = 13 up to n = 900.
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
    n_target = 900
    guard = 56  # 2^{-56} = 1.39e-17 < float64 eps

    print(f"=== Experiment 2F: Precision Asymptotic Discrimination up to n = {n_target} ===")
    F_seed = full_spectrum_up_to(n_seed)
    L_seed = len(F_seed)

    u_left_end = int(math.floor(n_target * math.log2(3))) - 30
    u_left = u_left_end - guard * (n_target - n_seed)
    u_right = int(math.ceil(n_target * math.log2(3))) + 20
    assert -u_left < L_seed // 2 and u_right < L_seed // 2

    W_init = -u_left
    F_win = np.concatenate([F_seed[L_seed - W_init :], F_seed[: u_right + 1]]).copy()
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

        k_lo = max(u_left, int(math.floor(n * math.log2(3))) - 25)
        k_hi = min(u_right, int(math.ceil(n * math.log2(3))) + 10)
        amps = np.abs(F_win[k_lo - u_left : k_hi - u_left + 1])
        rel_idx = int(np.argmax(amps))
        k_star = k_lo + rel_idx
        M_local = float(amps[rel_idx])
        log_M = log_scale + math.log(M_local)

        max_all = float(np.max(np.abs(F_win)))
        if max_all < 1e-6 or max_all > 1e6:
            F_win /= max_all
            log_scale += math.log(max_all)

        rows.append({
            "n": n,
            "log_M": log_M,
            "k_star": k_star,
            "gap": n * math.log2(3) - k_star,
        })

    elapsed = time.perf_counter() - t0
    lambda_col = math.log(3) + (math.log2(3) - 1) * math.log(math.log2(3) - 1) - math.log2(3) * math.log(math.log2(3))
    by_n = {r["n"]: r for r in rows}
    print(f"Completed to n = {n_target} in {elapsed:.2f}s (Lambda_Col = {lambda_col:.10f})")

    print(f"\n  {'n':>4s} {'log_M':>12s} {'slope_100':>11s} {'R=lm+Lam*n':>11s} {'dR/dn_100':>11s} {'n*dR/dn':>9s} {'gap':>7s}")
    for n in [100, 200, 300, 400, 500, 600, 700, 800, 900]:
        r = by_n[n]
        R = r["log_M"] + lambda_col * n
        if (n - 100) in by_n:
            r0 = by_n[n - 100]
            R0 = r0["log_M"] + lambda_col * (n - 100)
            sl = -(r["log_M"] - r0["log_M"]) / 100.0
            dR = (R - R0) / 100.0
            ndR = (n - 50) * dR
        else:
            sl = dR = ndR = float("nan")
        print(f"  {n:4d} {r['log_M']:12.5f} {sl:11.7f} {R:11.5f} {dR:11.7f} {ndR:9.4f} {r['gap']:7.3f}")

    print("\nRolling 3-parameter fits (log M = a - c*n - d*log(n)):")
    fits = {}
    for lo, hi in [(200, 400), (300, 500), (400, 600), (500, 700), (600, 800), (700, 900), (500, 900)]:
        sub = [r for r in rows if lo <= r["n"] <= hi]
        ns = np.array([r["n"] for r in sub], dtype=np.float64)
        lm = np.array([r["log_M"] for r in sub], dtype=np.float64)
        X3 = np.column_stack([np.ones_like(ns), -ns, -np.log(ns)])
        c3, _, _, _ = np.linalg.lstsq(X3, lm, rcond=None)
        rss3 = float(np.sum((lm - X3 @ c3) ** 2))
        fits[f"{lo}..{hi}"] = {
            "c_free": float(c3[1]),
            "c_minus_Lambda_Col": float(c3[1] - lambda_col),
            "d_free": float(c3[2]),
            "rss": rss3,
        }
        print(f"  n={lo:3d}..{hi:3d} | c_free={c3[1]:.8f} (c-Lam={c3[1]-lambda_col:+.8f}) | d_free={c3[2]:.5f} | rss={rss3:.3e}")

    # Also test 4-param fit with 1/n term on n=300..900: log M = a - c*n - d*log(n) + e/n
    sub = [r for r in rows if 300 <= r["n"] <= 900]
    ns = np.array([r["n"] for r in sub], dtype=np.float64)
    lm = np.array([r["log_M"] for r in sub], dtype=np.float64)
    X4 = np.column_stack([np.ones_like(ns), -ns, -np.log(ns), 1.0 / ns])
    c4, _, _, _ = np.linalg.lstsq(X4, lm, rcond=None)
    rss4 = float(np.sum((lm - X4 @ c4) ** 2))
    print(f"\n4-param fit (n=300..900): c={c4[1]:.8f} (c-Lam={c4[1]-lambda_col:+.8f}), d={c4[2]:.5f}, e={c4[3]:.3f}, rss={rss4:.3e}")

    out_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp2f_n900_discrimination.json")
    out_path.write_text(
        json.dumps(
            {
                "Lambda_Col": lambda_col,
                "elapsed_sec": round(elapsed, 3),
                "fits": fits,
                "fit_4param_300_900": {
                    "a": float(c4[0]),
                    "c": float(c4[1]),
                    "c_minus_Lambda_Col": float(c4[1] - lambda_col),
                    "d": float(c4[2]),
                    "e": float(c4[3]),
                    "rss": rss4,
                },
                "milestones": [by_n[n] for n in range(50, n_target + 1, 50)],
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
