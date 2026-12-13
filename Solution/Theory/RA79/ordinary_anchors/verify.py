"""Run the finite checks in the fixed-anchor proof without leaving build products."""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
INC = ROOT / "incidences"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jobs",
        type=int,
        default=4,
        help="workers for the four- and five-class checks",
    )
    parser.add_argument(
        "--graphs", action="store_true",
        help="also check the earlier proof by counting incidences",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    python = [sys.executable, "-B", "-u"]

    def run(*cmd, cwd=INC, data=None, capture=False):
        return subprocess.run(
            cmd,
            cwd=cwd,
            input=data,
            stdout=subprocess.PIPE if capture else None,
            check=True,
        ).stdout

    with tempfile.TemporaryDirectory() as tmp:

        def compile_program(name):
            path = Path(tmp) / name
            run(
                "g++",
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                name + ".cpp",
                "-o",
                path,
            )
            return path

        print("Seven supports at a single end", flush=True)
        run(*python, ROOT / "tails" / "seven.py")
        if args.graphs:
            print("Nine selected high supports", flush=True)
            run(*python, "nine.py")
            search = compile_program("incidence")
            for n in ["8", "7", "6"]:
                print("Incidence graphs", n, flush=True)
                graphs = run(*python, "graphs.py", n, capture=True)
                out = run(search, n, data=graphs, capture=True)
                print("\n".join(out.decode().splitlines()[-7:]), flush=True)
        print("Six at both ends", flush=True)
        one = compile_program("one")
        output = run(*python, ROOT / "tails" / "one.py", one, capture=True)
        if args.graphs:
            earlier = run(*python, "one.py", one, capture=True)
            assert output == earlier, "The two reductions produced different tables"
        run(*python, "both.py", data=output)

    for case in ["allfive", "allfour"]:
        print(case, flush=True)
        run(*python, "verify.py", str(args.jobs), cwd=ROOT / case)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
