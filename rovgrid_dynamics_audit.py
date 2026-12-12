"""ROVGRID: reproducible audit of the original unit-weight torus.
Python standard library only. Experimental targets are used only for comparison.
"""
from math import cos, pi, sqrt
from fractions import Fraction

p,q=24,37
N=p*q
assert len({(i%p,i%q) for i in range(N)})==888
orbits={frozenset(((a+6*k)%p,b) for k in range(4))
        for a in range(p) for b in range(q)}
assert len(orbits)==222 and all(len(o)==4 for o in orbits)
L=[4-2*cos(2*pi*m/p)-2*cos(2*pi*n/q)
   for m in range(p) for n in range(q)]
positive=[v for v in L if v>1e-12]
K=137+Fraction(36,1000)-N*Fraction(1,37*N)**2
assert K==Fraction(20823853399,151959000)
print("alpha inverse candidate:",K,float(K))
print("unshifted gap and max:",min(positive),max(L))
print("unshifted max eigenvalue ratio:",max(L)/min(positive))
print("unshifted max square-root ratio:",sqrt(max(L)/min(positive)))
print("shifted max eigenvalue ratio:",1+max(L))
print("shifted max square-root ratio:",sqrt(1+max(L)))
for target in (206.7682827,1836.152673426):
    nearest=min((a/b for a in positive for b in positive),
                key=lambda r:abs(r-target))
    print("target, nearest unshifted ratio, relative error:",target,nearest,abs(nearest/target-1))
# All shifted eigenvalues are between 1 and 9 analytically.
# Thus their ratios cannot describe either measured mass ratio directly.
# The calculation does not rule out other operators or composite excitations.
