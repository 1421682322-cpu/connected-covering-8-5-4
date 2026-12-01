"""Classify 8-point triple covers up to 20 edges by 6/7-point restrictions."""
from collections import Counter
from itertools import combinations, permutations, product


def subsets(n, k):
    return tuple(sum(1 << i for i in a) for a in combinations(range(n), k))


def images(family, n):
    for perm in permutations(range(n)):
        subs = [sum(1 << perm[i] for i in range(n) if t & (1 << i)) for t in family]
        yield tuple(sorted(subs))


def generate(n, cap, bases):
    pairs = subsets(n - 1, 2)
    triples = subsets(n - 1, 3)
    for base in bases:
        missing = set(triples) - set(base)
        # A triangle of old vertices forms a quadruple with the new point.
        # Each missing triangle must contain at least one pair from its link.
        failures = {p: sum(1 << t for t in missing if p & t == p) for p in pairs}
        target = sum(1 << t for t in missing)
        for k in range(cap - len(base) + 1):
            if k * (n - 3) < len(missing):
                continue
            for link in combinations(pairs, k):
                hits = 0
                for p in link:
                    hits |= failures[p]
                if hits == target:
                    yield tuple(sorted(base + tuple(p | (1 << (n - 1)) for p in link)))


def orbit_reps(families, n):
    seen = set()
    reps = []
    for family in families:
        if family not in seen:
            reps.append(family)
            seen.update(images(family, n))
    return reps


def canonical_key(family, n):
    # Canonical labels are grouped by increasing degree. Only labels within
    # equal-degree classes can be permuted between degree-sorted copies.
    groups = {}
    for v in range(n):
        degree = sum(bool(t & (1 << v)) for t in family)
        groups.setdefault(degree, []).append(v)
    parts = [groups[d] for d in sorted(groups)]
    best = None
    for orders in product(*(permutations(part) for part in parts)):
        order = [v for group in orders for v in group]
        labels = {v: 1 << i for i, v in enumerate(order)}
        image = tuple(sorted(sum(labels[v] for v in order if t & (1 << v)) for t in family))
        if best is None or image < best:
            best = image
    return best


def component_sizes(family):
    remaining = set(family)
    sizes = []
    while remaining:
        stack = [remaining.pop()]
        count = 0
        while stack:
            t = stack.pop()
            count += 1
            neighbors = {u for u in remaining if (u & t).bit_count() == 2}
            stack.extend(neighbors)
            remaining -= neighbors
        sizes.append(count)
    return tuple(sorted(sizes))


def main():
    bases = [()]
    for n, cap in enumerate([1, 3, 6, 12], 4):
        bases = orbit_reps(generate(n, cap, bases), n)
        print(f"{n} vertices: {len(bases)} classes, sizes {sorted(set(map(len, bases)))}")
    representatives = {canonical_key(f, 8) for f in generate(8, 20, bases)}
    assert len(representatives) == 6 and all(len(f) == 20 for f in representatives)
    counts = Counter(component_sizes(f) for f in representatives)
    assert counts == {(20,): 3, (3, 7, 10): 1, (7, 13): 1, (8, 12): 1}
    for sizes, count in sorted(counts.items()):
        print(f"Component orders {sizes}: {count} isomorphism class(es)")
    return counts


if __name__ == "__main__":
    main()
