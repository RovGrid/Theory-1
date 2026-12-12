"""Independent exact finite audit of the E8 Gram parity lock."""
from functools import reduce
from operator import xor
from z3 import BitVec, BitVecVal, Extract, Solver, unsat

G=[[2,1,1,1,1,1,1,0],[1,2,1,1,1,1,0,1],
[1,1,2,1,1,0,1,1],[1,1,1,2,0,1,1,1],
[1,1,1,0,2,0,0,0],[1,1,0,1,0,2,0,0],
[1,0,1,1,0,0,2,0],[0,1,1,1,0,0,0,2]]
cols=[7,24,124,188,11,36,125,194]
def b(x,i): return (x>>i)&1
def qg(x):
    return (sum(G[i][i]//2*b(x,i) for i in range(8))+
            sum(G[i][j]*b(x,i)*b(x,j) for i in range(8) for j in range(i+1,8)))%2
def qh(x): return reduce(xor,(b(x,i)&b(x,i+4) for i in range(4)),0)
def qe(x): return qh(x)^b(x,0)^b(x,4)
def phi(x): return reduce(xor,(c for i,c in enumerate(cols) if b(x,i)),0)
assert len({phi(x) for x in range(256)})==256
assert all(qg(phi(x))==qh(x) for x in range(256))
assert sum(qg(x)==0 for x in range(256))==136
assert sum(qe(x)==0 for x in range(256))==120
print("Gram isometry:",cols,"136 vs 120 zeros")
# All singular subspaces, deduplicated by their point sets.
sing=[x for x in range(256) if not qe(x)]
spaces={frozenset([0])}
counts=[len(spaces)]
for d in range(1,5):
    spaces={S | frozenset(x^y for y in S)
            for S in spaces for x in sing if x not in S
            if all(not qe(x^y) for y in S)}
    counts.append(len(spaces))
assert counts==[1,119,1071,765,0]
print("Elliptic singular subspaces by dimension:",counts)
# Solver cross-check: independent 4 vectors with all nonzero
# linear combinations singular would span a 4-dimensional singular space.
vs=[BitVec(f'v{i}',8) for i in range(4)]
def bz(x,i): return Extract(i,i,x)
def qez(x): return reduce(xor,(bz(x,i)&bz(x,i+4) for i in range(4)))^bz(x,0)^bz(x,4)
s=Solver()
for m in range(1,16):
    x=reduce(xor,(v for i,v in enumerate(vs) if (m>>i)&1),BitVecVal(0,8))
    s.add(x!=0,qez(x)==0)
# An ordered basis exists for every subspace; use a safe symmetry break.
from z3 import ULT
for i in range(3): s.add(ULT(vs[i],vs[i+1]))
assert s.check()==unsat
print("UNSAT: elliptic form has no four-dimensional totally singular subspace.")
