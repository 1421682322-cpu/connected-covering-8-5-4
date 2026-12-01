"""Check the six optimal (8,5,4) coverings in Klas Markström's archive."""

import argparse
import hashlib
from itertools import combinations
from pathlib import Path
from urllib.request import Request, urlopen


SOURCE = (
    "http://abel.math.umu.se/~klasm/Data/hypergraphs/"
    "coveringdesign/covdes-n=8-k=5-t=4"
)
SHA256 = "513170b8500da425e512dc6c05313245184aa674b4457815908cd738f95c80ae"
POINTS = frozenset(range(1, 9))
WITNESS = (
    "124 125 126 134 135 136 178 236 237 238 "
    "278 345 378 456 457 458 467 468 567 568"
)
# The i-th digit is the image of point i in Markström's labelling.
RELABEL = "78234156"
# One pair per representative: (sorted component sizes, number of graph edges).
EXPECTED = [
    ([7, 13], 41), ([3, 7, 10], 45), ([20], 41),
    ([20], 41), ([20], 41), ([8, 12], 43),
]


def read_catalog(path):
    if path is None:
        request = Request(SOURCE, headers={"User-Agent": "Mozilla/5.0"})
        with urlopen(request, timeout=20) as response:
            raw = response.read()
    else:
        raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != SHA256:
        raise ValueError(f"Unrecognized catalog bytes (SHA-256 {digest})")
    records = [r.strip() for r in raw.decode("ascii").split("---") if r.strip()]
    return [
        {frozenset(map(int, line.split())) for line in record.splitlines()}
        for record in records
    ]


def component_sizes_and_edges(blocks):
    graph = {a: {b for b in blocks if len(a & b) == 4} for a in blocks}
    remaining = set(graph)
    sizes = []
    while remaining:
        stack = [remaining.pop()]
        size = 0
        while stack:
            block = stack.pop()
            size += 1
            neighbors = remaining & graph[block]
            remaining -= neighbors
            stack.extend(neighbors)
        sizes.append(size)
    return sorted(sizes), sum(map(len, graph.values())) // 2


def verify(path):
    catalog = read_catalog(path)
    if len(catalog) != len(EXPECTED):
        raise ValueError(f"Expected six designs, found {len(catalog)}")
    for index, (blocks, reference) in enumerate(zip(catalog, EXPECTED), 1):
        if len(blocks) != 20 or any(len(b) != 5 or not b <= POINTS for b in blocks):
            raise ValueError(f"Invalid block family in design {index}")
        covered = {q for b in blocks for q in combinations(sorted(b), 4)}
        if len(covered) != 70:
            raise ValueError(f"Design {index} covers {len(covered)} four-sets")
        sizes, edges = component_sizes_and_edges(blocks)
        if (sizes, edges) != reference:
            raise ValueError(f"Unexpected graph in design {index}: {sizes}, {edges}")
        print(f"Design {index}: component sizes {sizes}, {edges} edges")

    if set(RELABEL) != set("12345678") or len(RELABEL) != 8:
        raise ValueError("Invalid relabelling")
    relabelled = {
        POINTS - {int(RELABEL[int(digit) - 1]) for digit in triple}
        for triple in WITNESS.split()
    }
    if relabelled != catalog[2]:
        raise ValueError("Relabelled witness differs from catalog design 3")
    print(f"Witness maps onto design 3 under 12345678 -> {RELABEL}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, help="use a local copy of the archive file")
    verify(parser.parse_args().file)
