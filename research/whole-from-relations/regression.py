#!/usr/bin/env python3
from itertools import combinations,product
from collections import Counter
from math import comb
import json
E=[tuple(int(i==j) for j in range(4)) for i in range(4)]
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def diff(S):return Counter(sub(a,b) for a,b in product(S,repeat=2) if a!=b)
R=set(diff(E)); Z=(0,)*4
assert len(R)==12
# Consume only vectors; labels and original vertices are not used in clique search.
cliques=[frozenset(c) for k in range(1,13) for c in combinations(sorted(R),k)
         if all(sub(a,b) in R for a,b in combinations(c,2))]
maximal=[c for c in cliques if not any(c<d for d in cliques)]
assert Counter(map(len,cliques))=={1:12,2:24,3:8}
assert len(maximal)==8
assert all(diff(c|{Z})==diff(E) for c in maximal)
# All anchored candidates arise from translation or central inversion.
expected={frozenset(sub(a,b) for a in E) for b in E}
expected|={frozenset(sub(b,a) for a in E) for b in E}
assert {c|{Z} for c in maximal}==expected
# A counterexample with equal complete directed difference multisets.
A=(0,1,4,10,12,17);B=(0,1,8,11,13,17)
def distances(S):return Counter(a-b for a,b in product(S,repeat=2) if a!=b)
assert distances(A)==distances(B)
assert A!=B and tuple(sorted(17-a for a in A))!=B
balls=[]
for r in range(7):
    ball={v for v in product(range(-r,r+1),repeat=4)
          if sum(v)==0 and sum(max(0,x) for x in v)<=r}
    assert len(ball)==1+sum(10*k*k+2 for k in range(1,r+1))
    balls.append(len(ball))
print(json.dumps({"roots":len(R),"cliques":dict(Counter(map(len,cliques))),
 "maximal":len(maximal),"anchored_reconstructions":len(expected),
 "homometric_control":"PASS","balls_0_to_6":balls},sort_keys=True))
