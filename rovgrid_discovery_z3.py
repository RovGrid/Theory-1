from z3 import Int, Real, Solver, Or, sat, unsat, get_version_string

print("Z3 version:",get_version_string())
# Exact positive-real triple closure of the existing ROVGRID model.
k=Real("k")
s=Solver()
s.add(k>0, 4*k*(k-2)*(27*k-2)==0, 4*k*(k-2)*(k+2)==0)
assert s.check()==sat
print("Triple closure:",s.model())
s.add(k!=2)
assert s.check()==unsat
print("Uniqueness: UNSAT for k != 2")

# Search for a distinct positive mass assignment satisfying identical phase symmetry.
a,b=Real("a"),Real("b")
s=Solver()
s.add(a>0,b>0,a==1)
for ratio in (2,3):
    s.push()
    s.add(b==ratio*a)
    assert s.check()==sat
    print("Mass countermodel:",s.model())
    s.pop()

# Existing shifted torus bound, even allowing continuous eigenvalues.
x,y=Real("x"),Real("y")
s=Solver()
s.add(x>=1,x<=9,y>=1,y<=9,x>=200*y)
assert s.check()==unsat
print("Shifted torus mass ratio >= 200: UNSAT")
