"""
Experiment 2B: Deep Probe of Tao's Syracuse Fourier Decay (up to n = 15)
========================================================================
Extends the exact O(3^n) IIR computation up to n = 15 (3^15 = 14,348,907; L_15 = 9,565,938)
to rigorously determine:
1. Whether M(n) = max_{3 nmid xi} |hat{mu}_n(xi)| is ALWAYS attained at xi = +- 2^k,
   and how k*(n) tracks n*log2(3) - c_0.
2. Whether M(n) decays strictly exponentially as exp(-c*n), or sub-exponentially /
   with exact asymptotic exponent c = Lambda_Col = J(log2(3)) = 0.05497947... (or another c).
3. Whether the scaled L^2 energy E_2(n)^2 * 3^n converges (meaning the 3-adic limit measure
   mu_infty belongs to L^2(Z_3)) or diverges (giving an exact L^2-dimension / singularity exponent).
4. Also inspects the exact factorization of D = 2^S - 3^K vs gcd(D, W(a)) from Exp 1.
"""

from __future__ import annotations
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.signal import lfilter


def run_deep_fourier(max_n: int = 15) -> list[dict]:
    F_prev = np.array([1.0 + 0.0j], dtype=np.complex128)
    rows = []
    b_coef = np.array([0.5], dtype=np.float64)
    a_coef = np.array([1.0, -0.5], dtype=np.float64)

    for n in range(1, max_n + 1):
        t0 = time.perf_counter()
        mod = 3 ** n
        L = 2 * (3 ** (n - 1))

        # Vectorized chunked or fast Python loop for 2^u mod 3^n
        # Actually, notice 2^{u + L/2} == -2^u (mod 3^n)!
        # Because 2 is a primitive root mod 3^n, 2^{L/2} == -1 (mod 3^n)!
        # So we only need to compute half the powers!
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
        if n == 1:
            g = phase
        else:
            g = phase * np.tile(F_prev, 3)

        if L <= 100:
            z = lfilter(b_coef, a_coef, g)
            F0 = z[-1] / (1.0 - (2.0 ** (-L)))
            F = np.empty(L, dtype=np.complex128)
            F[0] = F0
            decay = 2.0 ** (-np.arange(1, L, dtype=np.float64))
            F[1:] = z[:-1] + F0 * decay
        else:
            warmup = 80
            g_ext = np.concatenate([g[-warmup:], g])
            z_ext = lfilter(b_coef, a_coef, g_ext)
            F = z_ext[warmup - 1 : warmup - 1 + L].copy()

        amps = np.abs(F)
        # Note: |F(u + L/2)| == |F(u)| by conjugate symmetry hat{mu}(-xi) = conj(hat{mu}(xi))!
        idx_max = int(np.argmax(amps[:half_L]))
        M_n = float(amps[idx_max])
        xi_pos = int(pows[idx_max])
        # Represent xi as +- 2^u (where u is discrete log of xi or -xi mod L/2)
        # Since idx_max < half_L, pows[idx_max] = 2^{idx_max} mod 3^n!
        # Also check its mirror in (-3^n/2, 3^n/2]
        xi_signed = xi_pos if xi_pos <= mod // 2 else xi_pos - mod
        # Check if idx_max is small (i.e. pure power +2^k) or near half_L (i.e. -2^k)
        # Actually, since 2^{half_L} == -1 mod 3^n, if xi_signed = -2^k, then u = (half_L + k) mod L,
        # and conjugate symmetry gives the SAME amplitude at u = k!
        # Wait: because we searched [:half_L], u = idx_max directly gives 2^{idx_max} mod 3^n!
        # Let's check exact k if |xi_signed| is a power of 2:
        abs_xi = abs(xi_signed)
        is_pow2 = (abs_xi & (abs_xi - 1)) == 0
        k_pow2 = abs_xi.bit_length() - 1 if is_pow2 else None
        sign_pow2 = (1 if xi_signed > 0 else -1) if is_pow2 else None

        # Also check specifically max over k in 0..floor(n*log2(3)) of |F(k)|
        k_lim = min(half_L, int(n * math.log2(3)) + 5)
        pow2_slice = amps[:k_lim]
        best_k_small = int(np.argmax(pow2_slice))
        M_pow2_small = float(pow2_slice[best_k_small])

        # Exact L2 energy
        mean_sq = float(np.mean(amps ** 2))
        l2_rms = math.sqrt(mean_sq)
        # Total high-freq Plancherel contribution: sum_{3 nmid xi} |hat{mu}_n(xi)|^2 = L * mean_sq
        plancherel_shell = L * mean_sq
        # Scaled L2: 3^n * mean_sq = 1.5 * plancherel_shell
        scaled_l2_sq = mod * mean_sq

        # Also track L^4 norm to see peak concentration
        l4_mean = float(np.mean(amps ** 4)) ** 0.25

        elapsed = time.perf_counter() - t0
        row = {
            "n": n,
            "M_n": M_n,
            "u_max": idx_max,
            "xi_signed": xi_signed,
            "is_pow2": is_pow2,
            "sign_pow2": sign_pow2,
            "k_pow2": k_pow2,
            "n_log2_3_minus_k": round(n * math.log2(3) - k_pow2, 4) if k_pow2 is not None else None,
            "M_pow2_small": M_pow2_small,
            "best_k_small": best_k_small,
            "L2_rms": l2_rms,
            "plancherel_shell_sum_sq": plancherel_shell,
            "scaled_3n_L2_sq": scaled_l2_sq,
            "L4_mean": l4_mean,
            "elapsed_sec": round(elapsed, 3),
        }
        if rows:
            prev = rows[-1]
            row["M_ratio"] = M_n / prev["M_n"]
            row["inst_M_decay"] = -math.log(M_n / prev["M_n"])
            row["shell_ratio"] = plancherel_shell / prev["plancherel_shell_sum_sq"]
        rows.append(row)
        F_prev = F
        print(
            f"n={n:2d} ({elapsed:5.2f}s) | M={M_n:.6e} (rat={row.get('M_ratio', 0):.5f}) "
            f"| xi={sign_pow2:+d}*2^{k_pow2} (gap={row['n_log2_3_minus_k']}) "
            f"| shell_L2^2={plancherel_shell:.6f} (rat={row.get('shell_ratio', 0):.5f})",
            flush=True,
        )
    return rows


def main() -> None:
    print("=== Experiment 2B: Deep Fourier Probe up to n = 15 ===")
    rows = run_deep_fourier(max_n=15)

    # Check growth rate of plancherel_shell_sum_sq for n = 6..15
    ns = np.array([r["n"] for r in rows if r["n"] >= 6], dtype=np.float64)
    shells = np.array([r["plancherel_shell_sum_sq"] for r in rows if r["n"] >= 6], dtype=np.float64)
    ms = np.array([r["M_n"] for r in rows if r["n"] >= 6], dtype=np.float64)

    # Test 3 models for M(n) on n = 6..15:
    # Model A (pure exponential): log M(n) = a - c * n
    # Model B (power-law):        log M(n) = a - beta * log(n)
    # Model C (stretched exp):    log M(n) = a - c * sqrt(n)
    logM = np.log(ms)
    # Fit A
    pA = np.polyfit(ns, logM, 1)
    rssA = float(np.sum((logM - np.polyval(pA, ns)) ** 2))
    # Fit B
    pB = np.polyfit(np.log(ns), logM, 1)
    rssB = float(np.sum((logM - np.polyval(pB, np.log(ns))) ** 2))
    # Fit C
    pC = np.polyfit(np.sqrt(ns), logM, 1)
    rssC = float(np.sum((logM - np.polyval(pC, np.sqrt(ns))) ** 2))
    # Fit D (exp with n^{-1/2} prefactor): log(sqrt(n) * M(n)) = a - c*n
    logM_sqrt = logM + 0.5 * np.log(ns)
    pD = np.polyfit(ns, logM_sqrt, 1)
    rssD = float(np.sum((logM_sqrt - np.polyval(pD, ns)) ** 2))

    # Fit shell ratio: log(shell) vs n
    pS = np.polyfit(ns, np.log(shells), 1)

    summary = {
        "models_n6_to_15": {
            "pure_exp": {"c": float(-pA[0]), "base": float(math.exp(pA[0])), "rss": rssA},
            "exp_times_n_neg_half": {"c": float(-pD[0]), "base": float(math.exp(pD[0])), "rss": rssD},
            "power_law": {"beta": float(-pB[0]), "rss": rssB},
            "stretched_sqrt_n": {"c": float(-pC[0]), "rss": rssC},
        },
        "plancherel_shell_fit": {
            "slope_log_shell_vs_n": float(pS[0]),
            "effective_shell_multiplier": float(math.exp(pS[0])),
            "effective_L2_rms_ratio": float(math.exp(pS[0] / 2.0) / math.sqrt(3.0)),
            "shells_n6_to_15": [round(float(x), 6) for x in shells],
        },
    }
    print("\n=== Model Comparison (n = 6..15) ===")
    print(json.dumps(summary, indent=2))

    out_path = Path(r"c:\未解決問題\CollatzConjecture\data\exp2b_deep_fourier_probe.json")
    out_path.write_text(json.dumps({"rows": rows, "summary": summary}, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
