"""Check the certificate directly in the original (8,5,4) covering model."""
from collections import Counter
from itertools import combinations


def verify():
    points = frozenset(range(1, 9))
    parts = [(1, 2, 3), (4, 5, 6), (7, 8)]
    triples = {frozenset(t) for part in parts for t in combinations(part, 3)}
    for part, successor in zip(parts, parts[1:] + parts[:1]):
        triples.update(frozenset((a, b, c)) for a, b in combinations(part, 2)
                       for c in successor)
    words = lambda labels: {frozenset(map(int, t)) for t in labels.split()}
    removed = words("123 234 235")
    added = words("237 238 345")
    assert removed <= triples and added.isdisjoint(triples)
    blocks = {points - t for t in (triples - removed) | added}
    assert len(blocks) == 20 and all(len(block) == 5 for block in blocks)
    multiplicity = Counter(sum(set(q) <= block for block in blocks)
                           for q in combinations(points, 4))
    assert multiplicity == {1: 48, 2: 17, 3: 2, 4: 3}
    graph = {a: {b for b in blocks if len(a & b) == 4} for a in blocks}
    reached = set()
    stack = [next(iter(graph))]
    while stack:
        block = stack.pop()
        if block not in reached:
            reached.add(block)
            stack.extend(graph[block] - reached)
    edge_count = sum(map(len, graph.values())) // 2
    assert reached == blocks and edge_count == 41
    print("Blocks:", " ".join(sorted("".join(map(str,sorted(b))) for b in blocks)))
    print("Covered 70/70. Multiplicities 1,2,3,4:", [multiplicity[k] for k in range(1,5)])
    print(f"Block graph: {len(reached)} vertices reached, {edge_count} edges.")


if __name__ == "__main__":
    verify()
