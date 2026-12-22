#!/usr/bin/env python3
"""Independent exact finite computations of the eight rewrite-bridge leaves.
Not a Metamath proof or a formal Lean-to-Python semantics certificate.
The model transcription is manual and pinned to the two source blobs.
"""
from itertools import product, combinations
from math import gcd, lcm
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PINS = {"ROVGRID_Euler_Totient.lean":"016f7889d9aadc5ac6f76b6c06541a5a3b52eb99","ROVGRID_Hopf160Concrete.lean":"e5fce5ff9035788d8fb88f870c509e548f447a4b"}
for path, expected in PINS.items():
    raw = (ROOT / path).read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if actual != expected:
        raise RuntimeError(f"Source changed: {path}; re-review model transcription")

def phi(n):
    return sum(gcd(k, n) == 1 for k in range(n))

totients = {n: phi(n) for n in range(1, 1025)}
codons = list(product(range(4), repeat=3))
edges = [(a,b) for a,b in combinations(codons, 2)
         if sum(x != y for x,y in zip(a,b)) == 1]

# These are the actual nested partitions defined in Hopf160Concrete.
fiber = [i // 4 for i in range(160)]
orbit = [min(f // 8, 3) for f in fiber]
glob = [0] * 160
def sizes(labels):
    return {x: labels.count(x) for x in set(labels)}
scale = lcm(*(c for part in (fiber, orbit, glob) for c in sizes(part).values()))
def average_scaled(labels):
    counts = sizes(labels)
    return [[scale // counts[x] if x == y else 0 for y in labels] for x in labels]
F, G, J = map(average_scaled, (fiber, orbit, glob))
P = [[a-b for a,b in zip(x,y)] for x,y in zip(F,G)]
Q = [[a+b for a,b in zip(x,y)] for x,y in zip(P,J)]

def exact_rank(matrix):
    # Fraction-free row elimination, with gcd simplification. All operations
    # are invertible over Q; multiplying a matrix by a nonzero scale preserves rank.
    a = [r[:] for r in matrix]
    k = 0
    for c in range(len(a[0])):
        pivot = next((i for i in range(k,len(a)) if a[i][c]), None)
        if pivot is None:
            continue
        a[k],a[pivot] = a[pivot],a[k]
        p = a[k][c]
        for i in range(k+1,len(a)):
            b = a[i][c]
            if not b:
                continue
            for j in range(c,len(a[i])):
                a[i][j] = p*a[i][j] - b*a[k][j]
            d = gcd(*a[i][c:])
            if d > 1:
                a[i][c:] = [v//d for v in a[i][c:]]
        k += 1
        if k == len(a):
            break
    return k

assert exact_rank([[1,2],[2,4]]) == 1
assert exact_rank([[1,2],[2,5]]) == 2
assert exact_rank([[0,0],[0,0]]) == 0
result = {
    "phi136": totients[136], "phi888": totients[888], "phi1024": totients[1024],
    "codon_count": len(codons), "mutation_edges": len(edges),
    "rank_P": exact_rank(P), "rank_Q": exact_rank(Q),
    "double_euler_closure": [a for a in range(1,1024)
                            if totients[a]==64 and totients[1024-a]==288],
}
expected = {"phi136":64,"phi888":288,"phi1024":512,"codon_count":64,
            "mutation_edges":288,"rank_P":36,"rank_Q":37,
            "double_euler_closure":[136,160]}
assert result == expected, (result, expected)
print(json.dumps({"scope":"independent finite computation, not formal Metamath discharge",
                  "source_blobs":PINS,"matrix_scale":scale,"results":result},indent=2))
