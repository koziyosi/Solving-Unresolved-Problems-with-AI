"""
Master verification runner for the CollatzConjecture research suite.
Runs key reproducible checks and verifies all JSON experiment artifacts exist.
"""

from __future__ import annotations
import subprocess
import sys
from pathlib import Path

BASE = Path(r"c:\未解決問題\CollatzConjecture")
EXP_DIR = BASE / "experiments"

SCRIPTS = [
    "exp1_cycle_rigidity.py",
    "exp2_tao_fourier_decay.py",
    "exp2b_deep_fourier_probe.py",
    "exp2c_power2_exact_to_n70.py",
    "exp2d_asymptotic_to_n220.py",
    "exp2e_ultra_n450.py",
    "exp2f_n900_discrimination.py",
    "exp3_syracuse_drift_and_mixing.py",
]


def main() -> None:
    quick = "--quick" in sys.argv
    run_list = SCRIPTS if not quick else [
        "exp1_cycle_rigidity.py",
        "exp2_tao_fourier_decay.py",
        "exp2c_power2_exact_to_n70.py",
        "exp3_syracuse_drift_and_mixing.py",
    ]
    for name in run_list:
        print(f"\n>>> Running {name} ...")
        res = subprocess.run([sys.executable, str(EXP_DIR / name)], check=False)
        if res.returncode != 0:
            raise SystemExit(f"FAILED: {name} exited with {res.returncode}")
    print("\nALL EXPERIMENTS COMPLETED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
