"""Ground Nat target for counts of units. No table of answers."""
from math import isqrt

# Each pattern uses tm variables in first-declared order. All inputs to a
# rule are discharged by an earlier proof or an explicit arithmetic witness.
RULES = {
    'no-zero': ('',[],'notprime z'),
    'no-one': ('',[],'notprime b1 z'),
    'composite': ('A B C',['ltN b1 z B','ltN b1 z C','= mul B C A'],'notprime A'),
    'tally-init': ('A',[],'tally A z z'),
    'tally-skip': ('A B C D E',['tally A B C','= add A B D','notprime D','= s B E'],'tally A E C'),
    'tally-hit': ('A B C D E F',['tally A B C','= add A B D','isprime D','= s B E','= s C F'],'tally A E F'),
    'tally-done': ('A B C',['tally A B C'],'= primeCount A B C'),
    'cong-primeCount': ('A B C D',['= A B','= C D'],'= primeCount A C primeCount B D'),
    'lt-witness': ('A B C',['= add A s C B'],'ltN A B'),
    'rem-witness': ('A B C D',['= add mul B C s D A','ltN s D B'],'nondiv A B'),
    'trial-start': ('A',[],'trial A b0 b1 z'),
    'trial-next': ('A B C',['trial A B','nondiv A B','= s B C'],'trial A C'),
    'trial-end': ('A B',['ltN b1 z A','trial A B','ltN A mul B B'],'isprime A'),
    'empty-zero': ('',[],'weights z b1 z b1 z'),
    'empty-one': ('',[],'weights b1 z b1 z b1 z'),
    'weights-old': ('A B C D E F',[
        'weights A B C','isprime D','= mul D E A','= mul D A F'],'weights F B C'),
    'weights-new': ('A B C D E F G H',[
        'weights A B C','isprime D','nondiv A D','= s E D','= mul D A F',
        '= mul D B G','= mul E C H'],'weights F G H'),
    'count-eval': ('A B C D E',[
        'weights A B C','= mul B D A','= mul C D E'],'= units A E'),
    'cong-units': ('A B',['= A B'],'= units A units B')
}


def header():
    lines = ['$c primeCount tally notprime $.','t-count $a tm primeCount x y $.','$c units ltN nondiv trial isprime weights $.','t-units $a tm units x $.']
    for label,(vs,hs,goal) in RULES.items():
        lines.append('${')
        if vs:
            lines.append('$v '+vs+' $.')
            for x in vs.split():
                lines.append(f'{label}-{x} $f tm {x} $.')
        for i,h in enumerate(hs):
            lines.append(f'{label}-{i} $e |- {h} $.')
        lines.append(f'{label} $a |- {goal} $.')
        lines.append('$}')
    return '\n'.join(lines)+'\n'


class Units:
    def __init__(self, compiler, num, app, need):
        self.c,self.n,self.app,self.need = compiler,num,app,need
        self.weights = {}
        self.tallies = {}
        self.classified = {}
        self.primes = {}
        self.hints = {}
        self.trace = {}

    def apply(self, label, terms, *proofs):
        vs,hs,goal = RULES[label]
        self.need(len(proofs)==len(hs),'missing arithmetic premise')
        sub = dict(zip(vs.split(),terms,strict=True))
        if label=='tally-done':
            statement=('=',('primeCount',terms[0],terms[1]),terms[2])
        elif label=='tally-init':
            statement=('tally',terms[0],self.n(0),self.n(0))
        elif label in ('no-zero','no-one'):
            statement=('notprime',self.n(int(label=='no-one')))
        elif goal.startswith('='):
            statement = ('=',('units',terms[0]),terms[-1])
        else:
            parts = goal.split()
            if label in ('empty-zero','empty-one'):
                statement = ('weights',self.n(int(label=='empty-one')),self.n(1),self.n(1))
            elif label=='trial-start':
                statement = ('trial',terms[0],self.n(2))
            else:
                statement = (parts[0],)+tuple(sub[x] for x in parts[1:])
        return self.c.emit(statement,self.app(label,terms,*proofs))

    def lt(self,a,b,gap):
        self.need(gap>=1,'nonpositive difference')
        c=self.n(gap-1)
        return self.apply('lt-witness',[a,b,c],self.c.nat_equal(('add',a,('s',c)),b))

    def nondiv(self,n,p):
        q,r=divmod(n,p)
        self.need(0<r<p,'zero remainder')
        a,b,c,d=map(self.n,(n,p,q,r-1))
        t=('s',d)
        return self.apply('rem-witness',[a,b,c,d],
                          self.c.nat_equal(('add',('mul',b,c),t),a),self.lt(t,b,p-r))

    def prime(self,p):
        self.need(2<=p<=1500,'outside finite prime range')
        if p in self.primes:return self.primes[p]
        a=self.n(p)
        proof=self.apply('trial-start',[a])
        d=2
        while d*d<=p:
            b,c=self.n(d),self.n(d+1)
            proof=self.apply('trial-next',[a,b,c],proof,self.nondiv(p,d),
                             self.c.nat_equal(('s',b),c))
            d+=1
        b=self.n(d)
        result=self.apply('trial-end',[a,b],self.lt(self.n(1),a,p-1),proof,
                          self.lt(a,('mul',b,b),d*d-p))
        self.primes[p]=result
        return result

    def product(self,a,b,c):
        return self.c.nat_equal(('mul',self.n(a),self.n(b)),self.n(c))

    def factors(self,n):
        self.need(0<=n<=1024,'outside finite unit range')
        if n in self.weights:return self.weights[n]
        if n<2:
            result=(1,1,self.apply('empty-one' if n else 'empty-zero',[]))
        else:
            p=self.hints.get(n)
            if p is None:
                p=next((d for d in range(2,isqrt(n)+1) if n%d==0),n)
            self.need(p>=2 and n%p==0,'incorrect factor')
            m=n//p
            prime=self.prime(p)
            a,b,prev=self.factors(m)
            prefix=[self.n(x) for x in (m,a,b,p)]
            if m%p==0:
                q=m//p
                proof=self.apply('weights-old',prefix+[self.n(q),self.n(n)],prev,prime,
                                 self.product(p,q,m),self.product(p,m,n))
                result=(a,b,proof)
            else:
                x,y=p*a,(p-1)*b
                proof=self.apply('weights-new',prefix+[self.n(j) for j in (p-1,n,x,y)],
                     prev,prime,self.nondiv(m,p),self.c.nat_equal(('s',self.n(p-1)),self.n(p)),
                     self.product(p,m,n),self.product(p,a,x),self.product(p-1,b,y))
                result=(x,y,proof)
        self.weights[n]=result
        return result

    def norm(self,t,value):
        c=self.c
        x,px=c.norm(t[1])
        n=value(x)
        self.need(n is not None,'open unit count')
        a,b,p=self.factors(n)
        q=n//a
        y=b*q
        proof=self.apply('count-eval',[self.n(i) for i in (n,a,b,q,y)],p,
                         self.product(a,q,n),self.product(b,q,y))
        if x!=t[1]:
            mid=('units',x)
            proof=c.eqt(t,mid,self.n(y),c.congr(t,mid,[px]),proof)
        return self.n(y),proof

    def classify(self,n):
        if n in self.classified:return self.classified[n]
        if n<2:
            out=False,self.apply('no-one' if n else 'no-zero',[])
        else:
            p=next((i for i in range(2,isqrt(n)+1) if n%i==0),None)
            if p is None:
                out=True,self.prime(n)
            else:
                q=n//p
                out=False,self.apply('composite',[self.n(x) for x in (n,p,q)],
                     self.lt(self.n(1),self.n(p),p-1),self.lt(self.n(1),self.n(q),q-1),
                     self.product(p,q,n))
        self.classified[n]=out
        return out

    def tally(self,t,value):
        c=self.c
        a,b=t[1:]
        start,size=value(a),value(b)
        self.need(start is not None and size is not None and start+size<=1500,
                  'range outside literal bounds')
        if start not in self.tallies:
            self.tallies[start]=[(0,self.apply('tally-init',[a]))]
        entries=self.tallies[start]
        while len(entries)<=size:
            i=len(entries)-1
            j,previous=entries[i]
            hit,cert=self.classify(start+i)
            ts=[self.n(x) for x in (start,i,j,start+i,i+1)]
            proofs=[previous,c.nat_equal(('add',a,ts[1]),ts[3]),cert,
                    c.nat_equal(('s',ts[1]),ts[4])]
            if hit:
                ts.append(self.n(j+1))
                proofs.append(c.nat_equal(('s',ts[2]),ts[5]))
            result=self.apply('tally-hit' if hit else 'tally-skip',ts,*proofs)
            entries.append((j+hit,result))
        total,p=entries[size]
        r=self.n(total)
        return r,self.apply('tally-done',[a,b,r],p)

    def match_range(self,h,args):
        s=self.c.s
        # Declaration and body IDs are in the digest-pinned export. Inspect
        # every constructor before interpreting it as a prime count.
        need=self.need
        def call(i,name,levels,n):
            op,xs=s.head(i)
            need(op[0]=='const' and s.name(op)==name and s.levels_are(op,levels)
                 and len(xs)==n,'unexpected range constructor '+name)
            return xs
        def lam(i):
            v=s.node(i)
            need(v[0]=='lam' and s.const(v[1],'Nat',()),'range binder')
            return v[2]
        need(not h[2] and len(args)==2,'range arguments')
        kind,typ,body,params=s.decls[h[1]]
        need((kind,typ,body,params)==('def',496,1496721,()),'range declaration')
        nat,filtered=call(lam(lam(body)),'List.length',(0,),2)
        ty,pred,seq=call(filtered,'List.filter',(0,),3)
        need(nat==ty and s.const(ty,'Nat',()),'range element')
        prop,inst=call(lam(pred),'Decidable.decide',(),2)
        x,=call(prop,'Nat.Prime',(),1)
        need(s.node(x)==('bvar',0) and call(inst,'Nat.decidablePrime',(),1)==[x],
             'range predicate')
        a,b,step=call(seq,"List.range'",(),3)
        need(s.node(a)==('bvar',1) and s.node(b)==('bvar',0) and
             self.c.nat(step)==self.n(1),'range order or stride')
