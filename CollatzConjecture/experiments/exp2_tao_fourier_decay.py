"""
Experiment 2: Exact High-Frequency Fourier Decay of Tao's Syracuse Random Variable
==================================================================================
Computes the EXACT characteristic function (Fourier coefficients)
    hat{mu}_n(xi) = E[ exp(-2*pi*i * xi * Syrac(Z / 3^n Z) / 3^n) ]
for ALL high frequencies xi in (Z / 3^n Z)^x (i.e. 3 does not divide xi),
using the exact O(3^n) multiplicative-order IIR recurrence:

Since 2 is a primitive root modulo 3^n with order L_n = phi(3^n) = 2 * 3^{n-1},
parametrizing xi = 2^u (mod 3^n) for u = 0, ..., L_n - 1 yields:
    F_n(u + 1) = (1/2) * (F_n(u) + g_n(u)),
where
    g_n(u) = exp(-2*pi*i * (2^u mod 3^n) / 3^n) * F_{n-1}(u mod L_{n-1}),
with F_0(0) = 1.

We first cross-verify against brute-force / exact PMF DFT for n = 1, 2, 3, 4,
then compute EXACT spectra up to n = 13 (3^13 = 1,594,323; L_13 = 1,062,882).
"""

from __future__ import annotations
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.signal import lfilter


def exact_pmf_brute(n: int) -> np.ndarray:
    """Compute exact probability distribution of X_n mod 3^n by dynamic programming for small n."""
    mod = 3 ** n
    L = 2 * (3 ** (n - 1))
    # Precompute 2^{-a} mod 3^n probabilities collapsed mod L
    denom = 1.0 - (2.0 ** (-L))
    probs_r = np.array([(2.0 ** (-r)) / denom for r in range(1, L + 1)], dtype=np.float64)
    inv2 = pow(2, -1, mod)
    inv2_pows = [pow(inv2, r, mod) for r in range(1, L + 1)]

    # Start from X_0 = 0
    pmf = np.zeros(1, dtype=np.float64)
    pmf[0] = 1.0
    for k in range(1, n + 1):
        mk = 3 ** k
        Lk = 2 * (3 ** (k - 1))
        dk = 1.0 - (2.0 ** (-Lk))
        pk = [(2.0 ** (-r)) / dk for r in range(1, Lk + 1)]
        inv2_k = pow(2, -1, mk)
        inv2_pows_k = [pow(inv2_k, r, mk) for r in range(1, Lk + 1)]
        new_pmf = np.zeros(mk, dtype=np.float64)
        for x_prev, p_prev in enumerate(pmf):
            if p_prev == 0.0:
                continue
            base = (1 + 3 * x_prev) % mk
            for r_idx in range(Lk):
                x_new = (base * inv2_pows_k[r_idx]) % mk
                new_pmf[x_new] += p_prev * pk[r_idx]
        pmf = new_pmf
    return pmf


def compute_exact_fourier_spectrum(max_n: int = 13) -> tuple[list[dict], dict]:
    """
    Compute exact Fourier spectrum F_n(u) = hat{mu}_n(2^u mod 3^n) for n = 1..max_n.
    Uses exact periodic IIR filter via scipy.signal.lfilter.
    """
    F_prev = np.array([1.0 + 0.0j], dtype=np.complex128)  # F_0(0) = 1
    results = []
    verification = {}

    for n in range(1, max_n + 1):
        t0 = time.perf_counter()
        mod = 3 ** n
        L = 2 * (3 ** (n - 1))

        # Compute powers 2^u mod 3^n for u = 0..L-1
        pows = np.empty(L, dtype=np.int64)
        val = 1
        for u in range(L):
            pows[u] = val
            val = (val << 1)
            if val >= mod:
                val -= mod

        # Construct g_n(u) = exp(-2*pi*i * 2^u / 3^n) * F_{n-1}(u mod L_{n-1})
        phase = np.exp((-2j * math.pi / mod) * pows)
        if n == 1:
            g = phase  # F_0 is identically 1
        else:
            # L_n = 3 * L_{n-1}, so tiling 3 times matches u mod L_{n-1}
            g = phase * np.tile(F_prev, 3)

        # Solve periodic recurrence: F(u+1) - 0.5*F(u) = 0.5*g(u), indices mod L.
        # Let y be solution with y[0] = 0:
        # y[u+1] = 0.5*y[u] + 0.5*g[u] for u = 0..L-1.
        # Note scipy lfilter([0.5], [1.0, -0.5], g) computes:
        #   z[u] = 0.5*g[u] + 0.5*z[u-1]  (with z[-1] = 0),
        # so z[u] corresponds to y[u+1]!
        # Specifically: z[0] = 0.5*g[0] = y[1], ..., z[L-1] = y[L].
        # For the exact periodic solution:
        #   F(0) = y[L] / (1 - 2^{-L})  (exact for all n; for L >= 60, 2^{-L} < 10^{-18})
        #   F(u) = y[u] + F(0) * 2^{-u}  for u = 0..L-1.
        # Wait: even cleaner & immune to overflow/underflow:
        # For L <= 100, use exact algebraic wrap-around.
        # For L > 100, prepend last 80 elements of g as warm-up so 2^{-80} < 10^{-24} << eps_float64!
        b_coef = np.array([0.5], dtype=np.float64)
        a_coef = np.array([1.0, -0.5], dtype=np.float64)

        if L <= 100:
            z = lfilter(b_coef, a_coef, g)  # z[k] = y[k+1], so y[L] = z[L-1]
            F0 = z[-1] / (1.0 - (2.0 ** (-L)))
            F = np.empty(L, dtype=np.complex128)
            F[0] = F0
            decay = 2.0 ** (-np.arange(1, L, dtype=np.float64))
            F[1:] = z[:-1] + F0 * decay
        else:
            warmup = 80
            g_ext = np.concatenate([g[-warmup:], g])
            z_ext = lfilter(b_coef, a_coef, g_ext)
            # z_ext[warmup - 1] is F(0), z_ext[warmup + u - 1] is F(u) for u >= 1
            F = z_ext[warmup - 1 : warmup - 1 + L].copy()

        # Self-verification for n <= 4 against brute-force PMF DFT
        if n <= 4:
            pmf = exact_pmf_brute(n)
            dft = np.fft.fft(pmf)  # dft[xi] = sum_x pmf[x] exp(-2*pi*i * xi * x / 3^n)
            ref = dft[pows]
            max_err = float(np.max(np.abs(F - ref)))
            verification[f"n={n}"] = {
                "max_abs_error_vs_exact_PMF_DFT": max_err,
                "pmf_sum": float(np.sum(pmf)),
            }

        amps = np.abs(F)
        idx_max = int(np.argmax(amps))
        M_n = float(amps[idx_max])
        xi_max = int(pows[idx_max])
        # Canonical signed representative in (-3^n/2, 3^n/2]
        xi_signed = xi_max if xi_max <= mod // 2 else xi_max - mod
        l2_rms = float(np.sqrt(np.mean(amps ** 2)))
        l1_mean = float(np.mean(amps))
        elapsed = time.perf_counter() - t0

        # Compute 3-adic digits of xi_max and -xi_max
        def to_base3(x: int, digits: int) -> list[int]:
            out = []
            for _ in range(digits):
                out.append(x % 3)
                x //= 3
            return out

        row = {
            "n": n,
            "mod": mod,
            "phi_3n": L,
            "M_n_max_fourier": M_n,
            "log_M_n_over_n": -math.log(M_n) / n,
            "L2_rms_high_freq": l2_rms,
            "log_L2_over_n": -math.log(l2_rms) / n,
            "L1_mean_high_freq": l1_mean,
            "xi_max": xi_max,
            "xi_max_signed": xi_signed,
            "xi_max_over_3n": xi_max / mod,
            "xi_max_base3_lsb": to_base3(xi_max, min(n, 10)),
            "elapsed_sec": round(elapsed, 4),
        }
        if results:
            prev_M = results[-1]["M_n_max_fourier"]
            prev_L2 = results[-1]["L2_rms_high_freq"]
            row["ratio_M_n_over_M_prev"] = M_n / prev_M
            row["inst_decay_rate_M"] = -math.log(M_n / prev_M)
            row["ratio_L2_over_L2_prev"] = l2_rms / prev_L2
            row["inst_decay_rate_L2"] = -math.log(l2_rms / prev_L2)
        results.append(row)
        F_prev = F

    return results, verification


def main() -> None:
    print("=== Experiment 2: Exact Tao Syracuse Fourier Decay (n = 1..13) ===")
    results, verification = compute_exact_fourier_spectrum(max_n=13)

    print("\n[1] Exactness Cross-Check vs. Brute-Force Exact PMF DFT:")
    for k, v in verification.items():
        print(f"  {k}: max_abs_err = {v['max_abs_error_vs_exact_PMF_DFT']:.3e}  (pmf_sum={v['pmf_sum']:.15f})")

    print(
        f"\n[2] Exact High-Frequency Fourier Spectrum of Syrac(Z/3^n Z):\n"
        f"  {'n':>2s} {'M(n)':>12s} {'M(n)/M(n-1)':>11s} {'-ln(M)/n':>9s} "
        f"{'L2_rms':>12s} {'L2/L2_p':>9s} {'-ln(L2)/n':>9s} {'xi_signed':>12s} {'xi/3^n':>9s}"
    )
    for r in results:
        rat_m = f"{r['ratio_M_n_over_M_prev']:.6f}" if "ratio_M_n_over_M_prev" in r else "   ---   "
        rat_l2 = f"{r['ratio_L2_over_L2_prev']:.6f}" if "ratio_L2_over_L2_prev" in r else "   ---   "
        print(
            f"  {r['n']:2d} {r['M_n_max_fourier']:12.6e} {rat_m:>11s} {r['log_M_n_over_n']:9.6f} "
            f"{r['L2_rms_high_freq']:12.6e} {rat_l2:>9s} {r['log_L2_over_n']:9.6f} "
            f"{r['xi_max_signed']:12d} {r['xi_max_over_3n']:9.6f}"
        )

    # Linear regression on log M(n) and log L2(n) for n = 5..13
    ns = np.array([r["n"] for r in results if r["n"] >= 5], dtype=np.float64)
    logM = np.array([math.log(r["M_n_max_fourier"]) for r in results if r["n"] >= 5], dtype=np.float64)
    logL2 = np.array([math.log(r["L2_rms_high_freq"]) for r in results if r["n"] >= 5], dtype=np.float64)
    slope_M, intercept_M = np.polyfit(ns, logM, 1)
    slope_L2, intercept_L2 = np.polyfit(ns, logL2, 1)

    fit_summary = {
        "fit_range": "n = 5..13",
        "max_fourier_exp_rate_c_infty": float(-slope_M),
        "max_fourier_base_exp_neg_c": float(math.exp(slope_M)),
        "max_fourier_prefactor": float(math.exp(intercept_M)),
        "L2_exp_rate_c_2": float(-slope_L2),
        "L2_base_exp_neg_c2": float(math.exp(slope_L2)),
        "L2_prefactor": float(math.exp(intercept_L2)),
    }
    print("\n[3] Exponential Fit Summary (n = 5..13):")
    for k, v in fit_summary.items():
        print(f"  {k:30s} = {v}")

    out_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp2_tao_fourier_decay.json")
    out_path.write_text(
        json.dumps(
            {
                "verification": verification,
                "spectrum": results,
                "exponential_fit": fit_summary,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nSaved results to {out_path}")


if __name__ == "__main__":
    main()
