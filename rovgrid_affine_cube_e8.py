"""ROVGRID affine cube construction: exact, independent E8 lattice certificate.
Requires sympy. No E8 roots or Gram matrix are input.
Construction A and the RM(1,3) construction of E8 are established mathematics.
"""
import itertools as it
from collections import Counter
import sympy as s

one, A = 1, 3
B = A - one
vertices = list(it.product(range(B), repeat=A))
N = len(vertices)
code = sorted({
    tuple((b + sum(x*y for x,y in zip(a,v))) % B for v in vertices)
    for a in vertices for b in range(B)
})
assert len(code) == 2**(A+one)
assert all(sum(x*y for x,y in zip(u,v)) % B == 0 for u in code for v in code)
dual = [v for v in it.product(range(B), repeat=N)
        if all(sum(x*y for x,y in zip(u,v)) % B == 0 for u in code)]
assert set(dual) == set(code)
assert all(sum(c) % 4 == 0 for c in code)
I = next(I for I in it.combinations(range(N), A+one)
         if len({tuple(c[i] for i in I) for c in code}) == len(code))
J = [j for j in range(N) if j not in I]
rows = [next(c for c in code if tuple(c[i] for i in I) ==
             tuple(int(j == k) for j in range(len(I)))) for k in range(len(I))]
rows += [tuple(B*int(i == j) for i in range(N)) for j in J]
M = s.Matrix(rows)
G = M*M.T/2
assert abs(M.det()) == 16 and G.det() == 1
assert all(G[i,i] % 2 == 0 for i in range(N))
assert all(z.q == 1 for z in G)
minors = [G[:i,:i].det() for i in range(1,N+1)]
assert all(v > 0 for v in minors)
roots = [tuple(2*sign*int(j == i) for j in range(N))
         for i in range(N) for sign in [-1,1]]
for c in code:
    if sum(c) == 4:
        for signs in it.product([-1,1], repeat=4):
            z = iter(signs)
            roots.append(tuple(next(z) if x else 0 for x in c))
assert len(set(roots)) == len(roots) == 240
assert all(sum(t*t for t in r) == 4 for r in roots)
assert all(tuple(t % 2 for t in r) in code for r in roots)
Mi = M.inv()
coordinates = [list(s.Matrix([r])*Mi) for r in roots]
assert all(t.q == 1 for c in coordinates for t in c)
classes = Counter(tuple(int(t) % 2 for t in c) for c in coordinates)
assert len(classes) == 120 and set(classes.values()) == {2}
print("Code weight histogram:", dict(sorted(Counter(map(sum,code)).items())))
print("Dual equals code:", set(dual)==set(code))
print("Generated Gram matrix:", G.tolist())
print("Leading principal minors:", minors)
print("Gram determinant:", G.det())
print("Roots:", len(roots), "root classes:", len(classes))
print("Quotient:", 2**N, "isotropic:", 2**N-len(classes))
# Identification uses the standard uniqueness theorem for even unimodular
# positive-definite lattices of rank eight. The choice of affine functions
# and Construction A is explicit, not forced by two numerical primitives.
