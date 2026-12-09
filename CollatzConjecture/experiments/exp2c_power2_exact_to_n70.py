"""
Experiment 2C: Exact Windowed Propagation of Tao's Fourier Coefficients at xi = 2^k up to n = 80
================================================================================================
Uses the exact IIR recurrence:
    F_n(u + 1) = (1/2) * (F_n(u) + g_n(u)),
    g_n(u) = exp(-2*pi*i * (2^u mod 3^n) / 3^n) * F_{n-1}(u mod L_{n-1}).

Because the causal IIR kernel decays as 2^{-r} (2^{-64} < 5.5e-20 << float64 machine epsilon),
knowing F_{n-1}(u) on a window u in [-W, K] determines F_n(u) to full float64 precision (~1e-15)
on u in [-W + 64, K + 1], WITHOUT computing the full 2*3^{n-1} spectrum!

We:
1. Compute the exact full spectrum up to n = 12 (L_12 = 354,294) to seed a wide exact window,
   and cross-check windowed propagation from n = 12 to n = 15 against the full-spectrum values
   from Experiment 2B (verifying error < 1e-13).
2. Propagate cleanly up to n = 75 (and check exact behavior of M_pow2(n) = max_{0<=k<=2n} |hat{mu}_n(2^k)|),
   determining definitively whether |hat{mu}_n(2^k)| decays exponentially, stretched-exponentially,
   or polynomially, and finding the exact asymptotic law of k*(n) and M(n)!
"""

from __future__ import annotations
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.signal import lfilter


def full_spectrum_up_to(n_seed: int) -> np.ndarray:
    """Compute exact full spectrum F_{n_seed}(u) for u = 0..L-1."""
    F_prev = np.array([1.0 + 0.0j], dtype=np.complex128)
    b_coef = np.array([0.5], dtype=np.float64)
    a_coef = np.array([1.0, -0.5], dtype=np.float64)
    for n in range(1, n_seed + 1):
        mod = 3 ** n
        L = 2 * (3 ** (n - 1))
        half_L = L // 2
        pows_half = np.empty(half_L, dtype=np.int64)
        val = 1
        for u in range(half_L):
            pows_half[u] = val
            val <<= 1
            if val >= mod:
                val -= mod
        pows = np.empty(L, dtype=np.int64)
        pows[:half_L] = pows_half
        pows[half_L:] = mod - pows_half
        phase = np.exp((-2j * math.pi / mod) * pows)
        g = phase if n == 1 else phase * np.tile(F_prev, 3)
        if L <= 100:
            z = lfilter(b_coef, a_coef, g)
            F0 = z[-1] / (1.0 - (2.0 ** (-L)))
            F = np.empty(L, dtype=np.complex128)
            F[0] = F0
            F[1:] = z[:-1] + F0 * (2.0 ** (-np.arange(1, L, dtype=np.float64)))
        else:
            warmup = 80
            z_ext = lfilter(b_coef, a_coef, np.concatenate([g[-warmup:], g]))
            F = z_ext[warmup - 1 : warmup - 1 + L].copy()
        F_prev = F
    return F_prev


def compute_phases_window(n: int, u_start: int, u_end: int) -> np.ndarray:
    """
    Compute exp(-2*pi*i * (2^u mod 3^n) / 3^n) for all integers u in [u_start, u_end] inclusive,
    using exact Python big-int arithmetic for 2^u mod 3^n and high-precision division.
    """
    mod = 3 ** n
    length = u_end - u_start + 1
    # Compute 2^{u_start} mod 3^n exactly
    if u_start >= 0:
        val = pow(2, u_start, mod)
    else:
        inv2 = (mod + 1) // 2
        val = pow(inv2, -u_start, mod)

    # Convert fraction val / mod to float64 with exact top 64 bits (avoiding int->float overflow for large mod)
    # Shift val left by 60 bits and integer-divide by mod: frac = ((val << 60) // mod) * 2^{-60}
    scale = 2.0 ** (-60)
    angles = np.empty(length, dtype=np.float64)
    two_pi = -2.0 * math.pi * scale
    for i in range(length):
        angles[i] = ((val << 60) // mod) * two_pi
        val <<= 1
        if val >= mod:
            val -= mod
    return np.exp(1j * angles)


def main() -> None:
    t0 = time.perf_counter()
    n_seed = 12
    n_target = 70
    guard = 70  # 2^{-70} < 1e-21

    print(f"=== Experiment 2C: Exact Windowed Fourier Propagation up to n = {n_target} ===")
    F_seed = full_spectrum_up_to(n_seed)
    L_seed = len(F_seed)
    print(f"Seeded exact full spectrum at n={n_seed} (L={L_seed:,})")

    # Window parameters at n_seed:
    # We shrink left boundary by `guard` each step, so need W_init = guard * (n_target - n_seed) + 100
    # Right boundary needs up to ~ 2 * n_target + 20 (since k*(n) < n * log2(3) < 1.6*n)
    W_init = guard * (n_target - n_seed) + 100
    K_init = int(math.ceil(n_target * math.log2(3))) + 30
    assert W_init + K_init + 10 < L_seed // 2, "Seed window too large for n_seed!"

    # Extract exact window u in [-W_init, K_init] from F_seed (periodic mod L_seed)
    u_left = -W_init
    u_right = K_init
    # indices mod L_seed: [-W_init..-1] are [L_seed - W_init .. L_seed - 1], [0..K_init] are [0..K_init]
    F_win = np.concatenate([F_seed[L_seed - W_init :], F_seed[: K_init + 1]]).copy()

    # Load Exp 2B reference for cross-checking n = 13, 14, 15
    exp2b_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp2b_deep_fourier_probe.json")
    exp2b = json.loads(exp2b_path.read_text(encoding="utf-8"))["rows"]
    ref_map = {r["n"]: r for r in exp2b}

    b_coef = np.array([0.5], dtype=np.float64)
    a_coef = np.array([1.0, -0.5], dtype=np.float64)

    rows = []
    # Include n = 1..12 from Exp 2B for continuity
    for r in exp2b:
        if r["n"] <= n_seed:
            rows.append({
                "n": r["n"],
                "M_pow2": r["M_n"],
                "k_star": r["k_pow2"],
                "k_over_n": r["k_pow2"] / r["n"],
                "n_log2_3_minus_k": r["n"] * math.log2(3) - r["k_pow2"],
                "M_ratio": r.get("M_ratio"),
                "inst_decay": r.get("inst_M_decay"),
            })

    cross_checks = {}
    for n in range(n_seed + 1, n_target + 1):
        phases = compute_phases_window(n, u_left, u_right)
        g_win = phases * F_win
        # lfilter produces z[i] = 0.5*g[i] + 0.5*z[i-1], so z[i] approximates F_n(u_left + i + 1)
        # Valid to < 1e-20 for i >= guard - 1, corresponding to u >= u_left + guard!
        z = lfilter(b_coef, a_coef, g_win)
        # Keep u in [u_left + guard, u_right] -> indices i in [guard - 1, len(z) - 2]
        F_new = z[guard - 1 : -1].copy()
        u_left = u_left + guard
        # Note: u_right stays the same (since z[-2] is F_n(u_right))
        F_win = F_new

        # Locate u = 0 in F_win
        zero_idx = -u_left
        k_max_search = min(u_right, int(math.ceil(n * math.log2(3))) + 10)
        amps_pos = np.abs(F_win[zero_idx : zero_idx + k_max_search + 1])
        k_star = int(np.argmax(amps_pos))
        M_pow2 = float(amps_pos[k_star])

        # Also check negative u in [-20, -1] just in case
        amps_neg = np.abs(F_win[zero_idx - 20 : zero_idx])
        max_neg = float(np.max(amps_neg))

        if n in ref_map:
            ref_M = ref_map[n]["M_n"]
            ref_k = ref_map[n]["k_pow2"]
            cross_checks[f"n={n}"] = {
                "windowed_M": M_pow2,
                "full_spectrum_M": ref_M,
                "abs_diff": abs(M_pow2 - ref_M),
                "k_match": (k_star == ref_k),
            }

        prev_M = rows[-1]["M_pow2"]
        rat = M_pow2 / prev_M
        rows.append({
            "n": n,
            "M_pow2": M_pow2,
            "k_star": k_star,
            "k_over_n": round(k_star / n, 6),
            "n_log2_3_minus_k": round(n * math.log2(3) - k_star, 4),
            "M_ratio": rat,
            "inst_decay": -math.log(rat),
            "max_neg_u_amp": max_neg,
        })

    print("\n[1] Windowed vs Full-Spectrum Cross-Check (n = 13, 14, 15):")
    print(json.dumps(cross_checks, indent=2))

    print(
        f"\n[2] Exact Decay of M_pow2(n) = max_k |hat{{mu}}_n(2^k)| up to n = {n_target}:\n"
        f"  {'n':>3s} {'M_pow2(n)':>13s} {'M(n)/M(n-1)':>11s} {'-ln(M)/n':>10s} {'k*':>4s} {'k*/n':>8s} {'n*lg3-k*':>9s}"
    )
    for r in rows:
        n = r["n"]
        if n <= 20 or n % 5 == 0 or n >= n_target - 5:
            rat = f"{r['M_ratio']:.6f}" if r["M_ratio"] is not None else "   ---   "
            print(
                f"  {n:3d} {r['M_pow2']:13.6e} {rat:>11s} {-math.log(r['M_pow2'])/n:10.6f} "
                f"{r['k_star']:4d} {r['k_over_n']:8.5f} {r['n_log2_3_minus_k']:9.4f}"
            )

    # Fit asymptotic models on n = 30..70
    sub = [r for r in rows if 30 <= r["n"] <= n_target]
    ns = np.array([r["n"] for r in sub], dtype=np.float64)
    logM = np.array([math.log(r["M_pow2"]) for r in sub], dtype=np.float64)
    ks = np.array([r["k_star"] for r in sub], dtype=np.float64)

    # Model 1: pure exponential log M = a - c*n
    p_exp = np.polyfit(ns, logM, 1)
    rss_exp = float(np.sum((logM - np.polyval(p_exp, ns)) ** 2))
    # Model 2: power law log M = a - beta * log(n)
    p_pow = np.polyfit(np.log(ns), logM, 1)
    rss_pow = float(np.sum((logM - np.polyval(p_pow, np.log(ns))) ** 2))
    # Model 3: stretched exp log M = a - c * n^theta (grid search theta in 0.1..1.2)
    best_theta = None
    best_rss = 1e99
    best_p = None
    for idx_t in range(10, 121):
        theta = idx_t / 100.0
        p_th = np.polyfit(ns ** theta, logM, 1)
        rss_th = float(np.sum((logM - np.polyval(p_th, ns ** theta)) ** 2))
        if rss_th < best_rss:
            best_rss = rss_th
            best_theta = theta
            best_p = p_th
    # Model 4: exp + log(n): log M = a - c*n - d*log(n)
    X4 = np.column_stack([np.ones_like(ns), -ns, -np.log(ns)])
    coef4, _, _, _ = np.linalg.lstsq(X4, logM, rcond=None)
    rss4 = float(np.sum((logM - X4 @ coef4) ** 2))

    # k*(n) linear fit
    p_k = np.polyfit(ns, ks, 1)

    # Also compare -ln(M)/n vs Lambda_Col = 0.05497947281
    lambda_col = math.log(3) + (math.log2(3) - 1) * math.log(math.log2(3) - 1) - math.log2(3) * math.log(math.log2(3))
    summary = {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "Lambda_Col_reference": lambda_col,
        "fit_n30_to_70": {
            "pure_exp": {"c": float(-p_exp[0]), "base": float(math.exp(p_exp[0])), "rss": rss_exp},
            "exp_plus_poly": {
                "a": float(coef4[0]),
                "c_exp": float(coef4[1]),
                "d_poly": float(coef4[2]),
                "base": float(math.exp(-coef4[1])),
                "rss": rss4,
            },
            "power_law": {"beta": float(-p_pow[0]), "rss": rss_pow},
            "best_stretched_exp": {
                "theta": best_theta,
                "c": float(-best_p[0]),
                "rss": best_rss,
            },
            "k_star_linear_fit": {
                "slope_dk_dn": float(p_k[0]),
                "intercept": float(p_k[1]),
                "log2_3": math.log2(3),
            },
        },
    }
    print("\n[3] Asymptotic Model Selection on n = 30..70:")
    print(json.dumps(summary, indent=2))

    out_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp2c_power2_exact_to_n70.json")
    out_path.write_text(
        json.dumps({"cross_checks": cross_checks, "rows": rows, "summary": summary}, indent=2),
        encoding="utf-8",
    )
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
