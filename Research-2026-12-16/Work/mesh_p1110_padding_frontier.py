"""Extract the 28 padding cases and their direct successors from the relay template."""

import argparse
import re
from functools import cache
from pathlib import Path


def padding_frontier(source):
    def packed(name):
        bits = re.search(
            rf"let {name} \(j : ℕ\) := \(0x([0-9a-f]+) >>> \((\d+)\*j\)\)",
            source,
        )
        word, width = int(bits[1], 16), int(bits[2])
        return cache(lambda j: (word >> (width * j)) & ((1 << width) - 1))

    def pairs(name):
        body = re.search(rf"let {name} := \(\[(.*?)\] :", source)[1]
        return [(int(s), int(x)) for s, x in re.findall(r"\((\d+), (\d+)\)", body)]

    slot, refs, offset, terminal, pair, address, token = (
        packed(name) for name in ("slot", "refs", "offset", "terminal", "pair", "address", "token")
    )
    core_mask = int(re.search(r"let core \(s : ℕ\) := \(0x([0-9a-f]+)", source)[1], 16)
    rises = set(pairs("rises"))
    modulus = 2**21

    @cache
    def roster(s):
        start, length = divmod(offset(s), 16)
        return [slot(refs(start + j)) for j in range(length)]

    def coefficients(s, j):
        items = roster(s)
        item = items[j % len(items)] if items else 0
        return item % 32, item // 32 - 1024

    @cache
    def expand(depth, j):
        if depth == 0 or j < 517:
            return [terminal(j)]
        left, right = pair(j - 517) % 1024, pair(j - 517) // 1024
        return expand(depth - 1, left) + expand(depth - 1, right)

    def accepted(s, x):
        if (core_mask >> s) & 1 == 0:
            return False
        for j in range(13):
            g, b = coefficients(s, j)
            y = (3**g * x + b) % modulus
            for _ in range(11):
                if y % 2:
                    return True
                if y % 4:
                    break
                y //= 4
        return False

    def branches(s, x):
        i, c = divmod(x, 4)
        start, length = divmod(address(4 * s + c), 32)
        recipe = [d for j in range(length) for d in expand(10, token(start + j))]
        edges = []
        for d in recipe:
            v, k, t = d // 2048, (d // 128) % 16, d % 128
            g, b = coefficients(s, v)
            a = ((3 ** (g + k) * c + 3**k * b - (3 if k else 0)) // 4) % modulus
            edges.append((g + k, a, t))
        for u in range(4):
            q = i + u * 524288
            successors = set()
            for power, a, t in edges:
                y = (3**power * q + a) % modulus
                if accepted(t, y):
                    successors.add((power, t, y))
            yield sorted(successors)

    for s, x in pairs("affected"):
        eligible = accepted(s, x)
        choices = list(branches(s, x)) if eligible else []
        touched = [u for u, edges in enumerate(choices) if any((t, y) in rises for _, t, y in edges)]
        yield s, x, eligible, touched, choices


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inbox", type=Path)
    args = parser.parse_args()
    source = args.inbox.read_text(encoding="utf-8-sig").split("namespace ProofMesh.Node_p1110_43_predecessor_padding_v1", 1)[1]
    source = source.split("end ProofMesh.Node_p1110_43_predecessor_padding_v1", 1)[0]
    for s, x, eligible, touched, choices in padding_frontier(source):
        print(s, x, eligible, touched, choices)
