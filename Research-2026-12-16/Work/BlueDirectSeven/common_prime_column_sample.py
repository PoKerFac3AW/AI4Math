"""Enumerate the common positive and negative columns on one finite Blue box."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from decimal import Decimal, localcontext, ROUND_CEILING
from math import fsum, gcd, isqrt, log, prod
import argparse
import json


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


def factor(n, primes):
    powers = {}
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            powers[p] = powers.get(p, 0) + 1
            n //= p
    if n > 1:
        powers[n] = 1
    return powers


def batch_statistics(n, incidences, lower, upper):
    """Compress the two Abel sums to the coordinates at which counts change."""
    batch = [(r, value, sign) for r, value, sign in incidences if lower <= r < upper]
    by_prime = defaultdict(list)
    for r, value, sign in batch:
        by_prime[r].append((value, sign))
    primes = sorted(by_prime)
    changes = Counter()
    endpoint_terms, peak_terms, correction_terms = [], [], []
    max_endpoint = max_prefix = 0
    for i in reversed(range(len(primes))):
        r = primes[i]
        step = log(r) - (log(primes[i-1]) if i else 0)
        for value, sign in by_prime[r]:
            changes[value] += sign
        values = sorted(changes)
        prefix = peak = 0
        increments = []
        for j, value in enumerate(values):
            prefix += changes[value]
            peak = max(peak, prefix)
            right = values[j+1] if j+1 < len(values) else n
            increments.append(prefix * (1/log(value)-1/log(right)))
        endpoint_terms.append(step * prefix/log(n))
        correction_terms.append(step * fsum(increments))
        peak_terms.append(step * peak * (1/log(n//3+1)-1/log(n)))
        max_endpoint = max(max_endpoint, prefix)
        max_prefix = max(max_prefix, peak)
    actual = fsum(sign*log(r)/log(value) for r,value,sign in batch)
    endpoint = fsum(endpoint_terms)
    correction = fsum(correction_terms)
    upper_bound = endpoint + fsum(peak_terms)
    if abs(actual-endpoint-correction) > 1e-9 or actual > upper_bound+1e-9:
        raise ArithmeticError("Batch decomposition disagrees with direct summation.")
    return {"prime_range": [lower, upper], "positive_incidences": sum(s > 0 for _,_,s in batch),
            "negative_incidences": sum(s < 0 for _,_,s in batch), "direct_balance": actual,
            "endpoint_balance": endpoint, "prefix_correction": correction, "peak_upper_bound": upper_bound,
            "largest_positive_endpoint_count": max_endpoint, "largest_positive_rectangle_count": max_prefix}


def enumerate_columns(n, batches=(), outer_factors=()):
    if n < 256 or n % 2:
        raise ValueError("Expected an even N at least 256.")
    if any(j < 1 for j in outer_factors):
        raise ValueError("Outer-prime factors must be positive integers.")
    d = isqrt(isqrt(n))
    with localcontext() as ctx:
        ctx.prec = 60
        y = int(Decimal(d).ln().sqrt().exp())
        width = int(Decimal(d).ln().sqrt().sqrt().exp())
        square_cut = int((Decimal(n).ln() ** 9).to_integral_value(rounding=ROUND_CEILING))
        log_floor = int(Decimal(n).ln())
    depth = 0
    while (depth + 2) ** 3 <= log_floor:
        depth += 1
    first_u = next(u for u in range(2, d + 2) if n < u**5)
    ceiling_w = (2*n - 1) // (3*first_u*(first_u + 1))
    primes = primes_through(max(ceiling_w, isqrt(n), d))
    support = defaultdict(lambda: [0, 0])
    examples = {}
    incidences = []
    counts = Counter()
    comparable = Counter()
    reconstructed = Counter()
    for u in primes[bisect_left(primes, first_u):bisect_right(primes, d)]:
        if gcd(u, n) != 1:
            continue
        for vi in range(bisect_right(primes, u), len(primes)):
            v = primes[vi]
            a = u*v
            if a**12 > n**5:
                break
            if gcd(v, n) != 1:
                continue
            lower = bisect_right(primes, max(v, n // (3*a)))
            upper = bisect_right(primes, (2*n - 1) // (3*a))
            for w in primes[lower:upper]:
                counts["original_rows"] += 1
                reflected = n-a*w
                powers = factor(reflected, primes)
                square_part = prod(p**(e//2) for p,e in powers.items())
                if square_part > square_cut:
                    continue
                visible = [p for p in powers if p <= d]
                if len(visible) == 2:
                    p,q = visible
                    b = p*q
                    if b > d and p > y and q > p*y:
                        triple = len(powers) == 3 and all(e == 1 for e in powers.values())
                        if triple and (d*d <= (2**depth)*b or b <= d*width or d*d < y*b):
                            continue
                        sign = 0
                    else:
                        continue
                elif not visible and len(powers) >= 2:
                    sign = 1
                else:
                    continue
                counts[("positive_rows","negative_rows")[sign]] += 1
                if sign == 0:
                    for j in outer_factors:
                        if any(r > d and w <= j*r and r <= j*w for r in powers):
                            comparable[j] += 1
                for r in powers:
                    if outer_factors and r > d and 2*w <= r:
                        residue = n * pow(r, -1, a) % a
                        if residue != reflected//r or w != (n-r*residue)//a:
                            raise ArithmeticError("Reconstructed large-prime incidence differs from the row.")
                        reconstructed[sign] += 1
                    if r > d and batches:
                        incidences.append((r, reflected, 1 if sign == 0 else -1))
                    if r <= d or 3*r*d*d < 2*n:
                        continue
                    support[r][sign] += 1
                    if sign == 0:
                        examples.setdefault(r, (u,v,w,reflected,reflected//r))
    one_sided = sorted(r for r,(t,v) in support.items() if t and not v)
    return {"N":n,"D":d,"small_prime_limit":y,"lower_product_width":width,"upper_crossing_depth":depth,
            "comparable_positive_rows_by_factor": {j: comparable[j] for j in outer_factors},
            "reconstructed_incidences_r_at_least_twice_w": (
                {"positive": reconstructed[0], "negative": reconstructed[1]} if outer_factors else None),
            "batches": [batch_statistics(n, incidences, lower, upper) for lower,upper in batches],
            **counts,"nonempty_high_columns":len(support),"high_columns_with_positive_rows_and_no_negative_rows":len(one_sided),
            "first_exact_witness": ({"r":one_sided[0],"positive_rows":support[one_sided[0]][0],"negative_rows":0,
                                    "u_v_w_n_m":examples[one_sided[0]]} if one_sided else None)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("N", type=int, nargs="?", default=2**28)
    parser.add_argument("--batch", type=int, nargs=2, action="append", default=[], metavar=("LOW", "HIGH"))
    parser.add_argument("--outer-factor", type=int, action="append", default=[], metavar="J")
    args = parser.parse_args()
    print(json.dumps(enumerate_columns(args.N, args.batch, sorted(set(args.outer_factor))), indent=2))
