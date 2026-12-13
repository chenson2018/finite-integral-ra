"""Run all three single-end finite checks, including the four-group projections."""

import subprocess
import sys
from pathlib import Path


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    root = Path(__file__).resolve().parent
    for n, program in [(4, "four.py"), (5, "five.py"), (6, "verify.py")]:
        print(f"Checking {n} supports at one end", flush=True)
        subprocess.run([sys.executable, "-B", "-u", root / program], check=True)
    print("All three single-end checks passed.")
