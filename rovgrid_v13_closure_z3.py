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

# StrictCandidate regression: use the original shell family, not target constants
# as premises. Large dimensions use the separately proved Lean power bound;
# the finite branches below are exact real polynomial queries.
def strict_unsat(label, *constraints):
    solver = SolverFor('QF_NRA')
    solver.add(*constraints)
    result = solver.check()
    print(label, result)
    assert result == unsat, (label, result)

K = Real('strict_scale')
def shell(a, t):
    return ((t+1)**(a+1)-(t-1)**(a+1))/(a-1)
def half(a, k):
    return shell(a, (a-1)*k)/(a-1)
def volume(a, k):
    return (a-1)*((a+1)*k)**a
for a in (2, 3, 4):
    balance = shell(a, a*K)+half(a,K)==volume(a,K)
    strict_unsat('strict finite shell branch '+str(a), K>=1, balance,
                 K!=2 if a==3 else BoolVal(True))
N, X, Y, Z, B = Reals('strict_n strict_x strict_y strict_z strict_radix')
admitted = [K>=1, shell(3,3*K)+half(3,K)==volume(3,K)]
constructed = [N==8*K, X==N/2, Y==(7*N-1)/3-(N+1),
               Z==2*(N+1)-N/2, B==3*3+1]
strict_unsat('strict constructed chain counterexample', *(admitted+constructed),
    Or(N!=16, N*(N+1)/2!=half(3,K), X!=8, Y!=20, Z!=26,
       X*Y+X*Z+Y*Z!=shell(3,3*K), Y*Y+6*Y!=Y*Z,
       2*N*N+8!=Y*Z, B*B+B+1!=3*(3*3**2+3*3+1)))
witness=SolverFor('QF_NRA')
witness.add(*(admitted+constructed))
assert witness.check()==sat
# Dropping the scale bound is not justified: A=4 admits a subunit root.
counter=SolverFor('QF_NRA')
counter.add(K>0,K<1,shell(4,4*K)+half(4,K)==volume(4,K))
assert counter.check()==sat
print('SCOPED PASS: strict constructed chain and premise-removal negative control; not a full-corpus certificate.')
