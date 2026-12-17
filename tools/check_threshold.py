"""Exercise every choice of the modified task in Corollary 2 on a finite grid.

Run with python3 -I tools/check_threshold.py from the package root.
The formal obstruction for all possible schedules is proved in Lean.
"""
from pathlib import Path
import runpy

def check(k, n, d, requirements, word, chosen):
    # Apply the transposition to the labels of the relaxed construction.
    exchange = {"A": chosen, chosen: "A"}
    pos = {name: [] for name in requirements}
    for r in range(k):
        row = [exchange.get(t, t) for t in word[r*n:(r+1)*n]]
        if len(row) != n or set(row) != pos.keys():
            raise ValueError((k, n, chosen, "bad permutation", r + 1))
        for c, t in enumerate(row):
            pos[t].append(r*n + c)
    for task, times in pos.items():
        minimum = min(b-a for a, b in zip(times, times[1:]))
        # The witness meets every unaltered requirement. It misses the
        # chosen task's original bound by exactly one.
        if task == chosen:
            if minimum != d-1:
                raise ValueError((k, n, chosen, "threshold", minimum))
        elif minimum < requirements[task]:
            raise ValueError((k, n, chosen, "other gap", task, minimum))

def main():
    witness = runpy.run_path(str(Path(__file__).resolve().parents[1] / "p02_witness.py"))
    cases = choices = 0
    for k, n in witness["admissible_pairs"](12, 12):
        m, _, _, d = witness["params"](k, n)
        req = witness["requirements"](k, n)
        selected = {t for t, g in req.items() if g == d}
        expected = {"A", "B", "C"} | {"E%d" % i for i in range(3, m)}
        if selected != expected or len(selected) != k-2:
            raise ValueError((k, n, "task set", selected))
        word = witness["word_of"](k, n, witness["visits"](k, n, True))
        for task in sorted(selected):
            check(k, n, d, req, word, task)
            choices += 1
        cases += 1
    print("Corollary 2 witnesses PASS for %d sizes and %d choices of task" % (cases, choices))

if __name__ == "__main__":
    main()
