"""Count the two large-r classes before and after primality and survivor cuts."""
from bisect import bisect_right
from collections import Counter
from math import fsum, gcd, isqrt, log
import argparse
import json

from common_prime_column_sample import enumerate_columns, primes_through


def compare(n):
    if n < 3**12 or n % 2:
        raise ValueError("Expected an even N at least 3^12.")
    d = isqrt(isqrt(n))
    reference = enumerate_columns(n, outer_factors=(2,))
    y = reference["small_prime_limit"]
    width = reference["lower_product_width"]
    depth = reference["upper_crossing_depth"]
    # In both classes m>D and N-aw<2N/3. Likewise a>D bounds w.
    primes = primes_through(max(d, (2*n-1)//(3*(d+1))))
    prime_set = set(primes)
    visible_primes = primes[:bisect_right(primes, d)]
    pairs = {p*q: (p, q) for i, p in enumerate(visible_primes)
             for q in visible_primes[i+1:] if d < p*q}
    counts = {key: Counter(positive=0, negative=0) for key in
              ("integer_solutions", "prime_w", "both_primes", "survivors")}
    weights = {key: [] for key in ("both_primes", "survivors")}
    for u in visible_primes:
        if u**5 <= n or gcd(u, n) > 1:
            continue
        for iv in range(bisect_right(primes, u), len(primes)):
            v = primes[iv]
            a = u*v
            if a**12 > n**5:
                break
            if gcd(v, n) > 1:
                continue
            low = max(v+1, n//(3*a)+1)
            for m in range(d+1, a):
                if gcd(m, a*n) > 1 or (m not in pairs and m not in prime_set):
                    continue
                high = min((2*n-1)//(3*a), n//(a+2*m))
                residue = n * pow(a, -1, m) % m
                first = low + (residue-low) % m
                positive = m in pairs
                sign = "positive" if positive else "negative"
                for w in range(first, high+1, m):
                    counts["integer_solutions"][sign] += 1
                    if w not in prime_set:
                        continue
                    counts["prime_w"][sign] += 1
                    r = (n-a*w)//m
                    if r not in prime_set:
                        continue
                    counts["both_primes"][sign] += 1
                    signed_weight = (1 if positive else -1)*log(r)/log(m*r)
                    weights["both_primes"].append(signed_weight)
                    if positive:
                        p, q = pairs[m]
                        if (p <= y or q <= p*y or d*d <= 2**depth*m or
                                m <= d*width or d*d < y*m):
                            continue
                    counts["survivors"][sign] += 1
                    weights["survivors"].append(signed_weight)
    if counts["survivors"] != reference["reconstructed_incidences_r_at_least_twice_w"]:
        raise ArithmeticError("The original row enumeration disagrees with the cofactor enumeration.")
    return {"N": n, "D": d, "outer_condition": "2*w <= r", **counts,
            "signed_log_weights_approx": {key: fsum(v) for key, v in weights.items()}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", nargs="?", type=int, default=2**28)
    print(json.dumps(compare(parser.parse_args().N), indent=2))
