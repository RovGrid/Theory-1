"""ROVGRID necessity search: test weakened selection rules, not target numbers."""
from itertools import product
from z3 import Real, Solver, sat, unsat
from fractions import Fraction

# The affine evaluation family on F2^A: constant and coordinate generators.
# Testing generator products suffices by bilinearity.
results=[]
for A in range(1,9):
    pts=list(product((0,1),repeat=A))
    gen=[[1]*len(pts)]+[[x[i] for x in pts] for i in range(A)]
    self_orth=all(sum(x*y for x,y in zip(u,v))%2==0 for u in gen for v in gen)
    self_dual=self_orth and 2*(A+1)==2**A
    results.append((A,self_orth,self_dual))
    print("dimension",A,"self-orthogonal",self_orth,"self-dual",self_dual)
assert min(A for A,o,d in results if o)==3
assert [A for A,o,d in results if d]==[3]
assert (4,True,False) in results
print("Minimal affine self-orthogonality selects 3; self-orthogonality alone does not.")

k=Real("k")
V=128*k**3
S=256*k**2
H=16*k**3+4*k
T=32*k**2+4*k
shell=4*(3*k)**3+4*(3*k)
for name,rule in [("volume-square",V==S),("half-shell-triangle",H==T),("shell-balance",shell+H==V)]:
    s=Solver(); s.add(k>0,rule,k!=2)
    assert s.check()==unsat
    s=Solver(); s.add(k>0,rule)
    assert s.check()==sat
    print(name,"unique positive scale",s.model()[k])
s=Solver(); s.add(k>0,k==3)
assert s.check()==sat
print("Countermodel: positive k=3 remains admissible without a scale-selection rule.")
print("These tests do not derive affine closure, minimality or dimensional consistency from distinction.")
