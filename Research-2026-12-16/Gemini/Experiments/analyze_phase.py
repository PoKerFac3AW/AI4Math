import csv, math
from collections import defaultdict

base = r"C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data"

# 1. Analyze phase_steps.csv
by_a = defaultdict(list)
by_t = defaultdict(list)
with open(base + r"\phase_steps.csv") as f:
    for r in csv.DictReader(f):
        if r["case"] != "zeta":
            continue
        j = int(r["j"])
        t = int(r["t"])
        a = float(r["a"])
        rho = float(r["rho"])
        alpha = j / (t + 1)
        b = a * math.log(2**(t + 1))  # normalized window width a*log(2T)
        by_a[a].append((t, j, alpha, b, rho))
        by_t[t].append((a, j, alpha, b, rho))

print("=== Window Doubling rho_a statistics (zeta zeros, all 182 (j,t) pairs) ===")
print(f"{'a':>8} {'count':>6} {'mean(rho)':>10} {'max(rho)':>10} {'min(rho)':>10} {'rms(rho)':>10} {'mean(log1+rho)':>14}")
for a in sorted(by_a.keys()):
    vals = [x[4] for x in by_a[a]]
    n = len(vals)
    mean = sum(vals) / n
    rms = math.sqrt(sum(v*v for v in vals) / n)
    mlog = sum(math.log(1 + v) for v in vals) / n
    print(f"{a:8.4f} {n:6d} {mean:10.5f} {max(vals):10.5f} {min(vals):10.5f} {rms:10.5f} {mlog:14.6f}")

print("\n=== By height t=log2(T): max_j sum log(1+rho) and max_j sum rho_+ ===")
with open(base + r"\phase_summary.csv") as f:
    sum_by_t = defaultdict(list)
    for r in csv.DictReader(f):
        if r["case"] != "zeta":
            continue
        t = int(r["t"])
        j = int(r["j"])
        alpha = float(r["alpha"])
        end = float(r["end"])
        start = float(r["start"])
        spos = float(r["sum_positive"])
        sum_by_t[t].append((j, alpha, math.log(end / start), spos, end))

print(f"{'t':>4} {'#j':>4} {'max_alpha':>10} {'max_log(E1/E0)':>15} {'max_sum_pos':>12} {'max_E1':>10}")
for t in sorted(sum_by_t.keys()):
    rows = sum_by_t[t]
    print(f"{t:4d} {len(rows):4d} {max(x[1] for x in rows):10.4f} {max(x[2] for x in rows):15.6f} {max(x[3] for x in rows):12.6f} {max(x[4] for x in rows):10.5f}")
