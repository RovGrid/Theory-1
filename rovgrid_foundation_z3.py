"""Exact Z3 selection audit for the gated hyperbolic-pair family.
No target weight is imposed. Scope: quadratic Boolean functions of eight
variables, depending only on four pair products, symmetric under pair
permutations, nonconstant. Zero normalization is a separate hypothesis.
"""
from itertools import combinations, product
from functools import reduce
from z3 import Bool, BoolVal, Xor, Or, Not, Solver, sat, unsat, is_true

monomials = [()] + [(i,) for i in range(8)] + list(combinations(range(8), 2))
coeff = [Bool(f"c_{i}") for i in range(len(monomials))]
def xor_all(xs):
    return reduce(Xor, xs, BoolVal(False))
def value(x):
    return xor_all([c for m,c in zip(monomials,coeff) if all(x[i] for i in m)])
def products(x):
    return tuple(x[2*i]*x[2*i+1] for i in range(4))
def rep(p):
    return tuple(t for v in p for t in (v,v))
pts = list(product((0,1), repeat=8))
ps = list(product((0,1), repeat=4))
solver = Solver()
# No independent choice of coordinates within a pair.
for x in pts:
    solver.add(value(x) == value(rep(products(x))))
# All four pairs are interchangeable.
for p in ps:
    solver.add(value(rep(p)) == value(rep(tuple(sorted(p)))))
# Exclude constant functions, without imposing 136 or any other count.
solver.add(Or(*[value(rep(p)) != value((0,)*8) for p in ps]))
parity_coeff = [m in [(0,1),(2,3),(4,5),(6,7)] for m in monomials]
# Certify uniqueness of all nonconstant coefficients, leaving the constant free.
solver.push()
solver.add(Or(*[coeff[i] != BoolVal(parity_coeff[i]) for i in range(1,len(coeff))]))
assert solver.check() == unsat
solver.pop()
for zero in (True,False):
    solver.push()
    solver.add(coeff[0] == BoolVal(zero))
    assert solver.check() == sat
    model=solver.model()
    chosen=[m for m,c in zip(monomials,coeff) if is_true(model.eval(c,model_completion=True))]
    weight=sum(is_true(model.eval(value(x),model_completion=True)) for x in pts)
    assert weight == (136 if zero else 120)
    print("zero normalization =",zero,"ANF =",chosen,"support =",weight,"complement =",1024-weight)
    solver.add(Or(*[c != model.eval(c,model_completion=True) for c in coeff]))
    assert solver.check() == unsat
    solver.pop()
print("UNSAT: no alternative quadratic in the specified normalized family")
# Counterexamples to dimension selection by this grammar.
for m in range(1,7):
    even=(4**m+2**m)//2
    odd=(4**m-2**m)//2
    print("pairs",m,"ambient",2**(2*m+2),"even",even,"odd",odd)
print("No physical interpretation or unconditional dimension selection is proved.")
