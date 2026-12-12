from z3 import Real, Solver, sat, unsat
a,k=Real('a'),Real('k')
def check(label, constraints):
    s=Solver(); s.add(*constraints); r=s.check(); print(label,r)
    assert r==unsat
check("uniform large-dimension coefficient", [a>=5, 2*a*(a+1)>=(a-1)**3])
check("dimension 2", [k>=1,21*k*k+4==0])
check("dimension 4", [k>=1,8385*k**4-1140*k*k-8==0])
check("dimension 3 alternative scale", [k>=1,-4*k*(k-2)*(k+2)==0,k!=2])
s=Solver();s.add(k>0,k<1,8385*k**4-1140*k*k-8==0);assert s.check()==sat
print("real subunit scale at A=4: countermodel outside domain",s.model())
print("Uniform analytic power bound required for A>=5; Z3 confirms its coefficient inequality.")
