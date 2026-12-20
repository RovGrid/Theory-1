from z3 import *
from itertools import permutations, product
a,b,c=BitVecs('a b c',16)
s=Solver()
s.add(UGE(a,1), ULE(a,b), ULE(b,c), ULE(c,54),a+b+c==54,a*b+a*c+b*c==888)
sol=[]
while s.check()==sat:
    m=s.model(); t=tuple(m[x].as_long() for x in (a,b,c)); sol.append(t)
    s.add(Or(a!=t[0],b!=t[1],c!=t[2]))
assert s.check()==unsat and sorted(sol)==[(8,20,26),(10,16,28)]
F=[(160,208,520),(160,280,448)]
def rev(x): return int(str(x)[::-1])
def val(x,b):
    d=list(map(int,str(x)))
    return sum(v*b**(2-i) for i,v in enumerate(d)) if max(d)<b else None
assert [sum(map(rev,f)) for f in F]==[888,987]
assert all(sum(int(''.join(str(x)[i] for i in p)) for x in F[0])==888 for p in permutations(range(3)))
matches=[[(v,tuple(tuple(b for b in range(2,23) if val(x,b)==v) for x in f)) for v in f] for f in F]
assert matches==[[(160,((10,),(),())),(208,((),(10,),())),(520,((20,),(16,),(10,)))],[(160,((10,),(),())),(280,((14,),(10,),())),(448,((),(),(10,)))]]
def isolated(f): return [x for x in f if all((x&y)==0 for y in f if y!=x)]
assert list(map(isolated,F))==[[520],[]]
assert 280&(160+448)==0
def outputs(f):
    return {sum(((t>>sum(((x>>i)&1)<<j for j,x in enumerate(f)))&1)<<i for i in range(10)) for t in range(256)}
assert list(map(lambda f:len(outputs(f)),F))==[32,64]
assert (888&136,888^136,888|136,1023^888)==(8,1008,1016,135)
assert (111&17,520&136,160&136,208&136,520^512)==(1,8,128,128,8)
for n in range(1,1024):
    assert n&(-n%1024)==n&-n
H=[[70,40,10,400],[40,10,10,100],[200,6,2,0]]
assert list(map(sum,H))==[520,160,208] and list(map(sum,zip(*H)))==[310,56,22,500]
for f in [list(map(sum,H)),list(map(sum,zip(*H)))]:
    assert all(sum(int(''.join(str(x).zfill(3)[i] for i in p)) for x in f)==888 for p in permutations(range(3)))
assert sum([43,38,55])==136 and sum([140,54,830])==1024
print('PASS: Z3 bounded box classification; independent exact radix, digit, Boolean, matrix and low-bit checks.')

# Exact positive triangular inverse and radix roots, independent of the Lean tactic.
n=Real('n_v13_chain')
s=SolverFor('QF_NRA')
s.add(n>=0,n*(n+1)==272,n!=16)
assert s.check()==unsat
for coeff,lin,constant,root in [(1,6,-520,20),(2,0,-512,16),(1,1,-110,10)]:
    b=Real('b_v13_chain')
    s=SolverFor('QF_NRA')
    s.add(b>0,coeff*b*b+lin*b+constant==0,b!=root)
    assert s.check()==unsat
assert all(2*(d*(2*d)+d)==2*d*(2*d+1) for d in range(1,100))
print('PASS: conditional dependency chain algebra; explicit competing cuboid retained.')
