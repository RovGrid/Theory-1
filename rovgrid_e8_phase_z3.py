from z3 import *
from collections import Counter
from itertools import product
from collections import deque

edges = [(i,i+1) for i in range(6)] + [(2,7)]
word = [89,200,117,255,193,37,120,147]

def q(x):
    return (x.bit_count()+sum((x>>i&1)*(x>>j&1) for i,j in edges))%2

def W(x):
    for a in word:
        if q(x^a)^q(x)^q(a): x ^= a
    return x

def A(x): return W(x)^1

def cycle_hist(f, states):
    states=set(states)
    seen=set()
    hist=Counter()
    for x in sorted(states):
        if x in seen: continue
        u=x; n=0
        while u not in seen:
            assert u in states
            seen.add(u); n+=1; u=f(u)
        assert u==x
        hist[n]+=1
    return hist

def root_check():
    adj=[[j for j in range(8) if (min(i,j),max(i,j)) in edges] for i in range(8)]
    roots=set(); pending=deque([(1,0,0,0,0,0,0,0)])
    while pending:
        x=pending.popleft()
        if x in roots: continue
        roots.add(x)
        assert sum(t*t for t in x)-sum(x[i]*x[j] for i,j in edges)==1
        for i in range(8):
            y=list(x)
            y[i]-=2*x[i]-sum(x[j] for j in adj[i])
            if tuple(y) not in roots: pending.append(tuple(y))
    classes=Counter(sum((x[i]%2)<<i for i in range(8)) for x in roots)
    assert len(roots)==240 and len(classes)==120 and set(classes.values())=={2}
    assert set(classes)=={x for x in range(256) if q(x)}
    print("E8 roots:",len(roots),"mod-2 classes:",len(classes))

def qs(x):
    b=[Extract(i,i,x) for i in range(8)]
    r=BitVecVal(0,1)
    for t in b: r=r^t
    for i,j in edges: r=r^(b[i]&b[j])
    return r

def ws(x):
    for a in word:
        v=BitVecVal(a,8)
        x=If(qs(x^v)^qs(x)^qs(v)==1,x^v,x)
    return x

def af(x): return ws(x)^1
def power(f,x,n):
    for _ in range(n): x=f(x)
    return x

def prove(name,claim):
    s=Solver();s.add(Not(claim))
    result=s.check()
    print(name,result)
    assert result==unsat

if __name__=="__main__":
    root_check()
    assert Counter(map(q,range(256)))=={0:136,1:120}
    print("W cycles:",cycle_hist(W,[x for x in range(256) if q(x)]))
    print("A cycles:",cycle_hist(A,range(256)))
    assert cycle_hist(W,[x for x in range(256) if q(x)])=={4:30}
    assert cycle_hist(A,range(256))=={8:32}
    x,y=BitVecs("x y",8)
    prove("W preserves q",qs(ws(x))==qs(x))
    prove("W^4 identity",power(ws,x,4)==x)
    prove("W^2 no nonsingular fixed point",Implies(qs(x)==1,power(ws,x,2)!=x))
    prove("A^4 translation by 49",power(af,x,4)==x^49)
    prove("A^8 identity",power(af,x,8)==x)
    prove("A^4 no fixed point",power(af,x,4)!=x)
    prove("A preserves quadratic differences",qs(af(x)^af(y))==qs(x^y))
