"""Exact small catalysts and single-register corrections. Standard library only.

An entry is a pair (a,b) representing a+b*zeta, where zeta=i if p=2
and zeta=exp(2*pi*i/3) otherwise. All entries are integers or Fractions.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from random import Random
from records import record

Z=(0,0)
O=(1,0)
J=(0,1)

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def times(m,x):
    return m*x[0],m*x[1]

def total(it):
    s=Z
    for x in it:
        s=add(s,x)
    return s

def ident(n,m=None):
    if m is None:
        m=n
    return [[O if i==j else Z for j in range(m)] for i in range(n)]

class Quadratic:
    def __init__(self,p):
        assert p in (2,3)
        self.p=p
        self.unit=(O,J,(-1,0),(0,-1)) if p==2 else (O,J,(-1,-1),(-1,0),(0,-1),(1,1))
        self.pi=(1,1) if p==2 else (1,-1)
        self.basis=[[(Q(1,2),Q(1,2))]*2,
                    [(Q(1,2),Q(1,2)),(-Q(1,2),-Q(1,2))]]
        if p==3:
            self.basis=[[self.mul((Q(1,3),Q(2,3)),self.unit[(-x*y)%3])
                         for y in range(3)] for x in range(3)]
        self.inverse=self.star(self.basis)
        assert self.dot(self.basis,self.inverse)==ident(p)

    def mul(self,x,y):
        a,b=x
        c,d=y
        return a*c-b*d,a*d+b*c-(self.p-2)*b*d

    def conj(self,x):
        return (x[0]-(self.p-2)*x[1],-x[1])

    def dot(self,A,B):
        assert len(A[0])==len(B)
        return [[total(self.mul(x,y) for x,y in zip(row,col))
                 for col in zip(*B)] for row in A]

    def star(self,A):
        return [[self.conj(x) for x in col] for col in zip(*A)]

    def tensor(self,A,B):
        return [[self.mul(x,y) for x in r for y in s] for r in A for s in B]

    def gate(self,A,g):
        op,levels,power=g
        if op=="swap":
            i,j=levels
            A[i],A[j]=A[j],A[i]
        elif op=="phase":
            i,=levels
            A[i]=[self.mul(self.unit[power],x) for x in A[i]]
        else:
            assert op in ("B","Bdag") and len(levels)==self.p
            B=self.basis if op=="B" else self.inverse
            M=self.dot(B,[A[i] for i in levels])
            for i,row in zip(levels,M):
                A[i]=row

    def reduce(self,source):
        p=self.p
        n,m=len(source),len(source[0])
        A=[r[:] for r in source]
        assert self.dot(self.star(A),A)==ident(m)
        undo=[]
        def apply(op,levels,power=0):
            self.gate(A,(op,levels,power))
            undo.append(("Bdag" if op=="B" else op,levels,self.unit.index(self.conj(self.unit[power]))))
        for col in range(m):
            k0=10**6
            while True:
                v=[A[i][col] for i in range(col,n)]
                k=0
                while any(a.denominator!=1 or b.denominator!=1 for a,b in v):
                    v=[self.mul(x,self.pi) for x in v]
                    k+=1
                assert k<k0
                k0=k
                if k==0:
                    break
                raw=[(int(a),int(b)) for a,b in v]
                unitrows=[]
                for i,e in enumerate(raw,col):
                    if sum(e)%p==0:
                        continue
                    unitrows.append(i)
                    a=next(j for j,w in enumerate(self.unit)
                           if tuple(int(u)%p for u in self.mul(e,w))==O)
                    if a:
                        apply("phase",(i,),a)
                assert unitrows and len(unitrows)%p==0
                for i in range(0,len(unitrows),p):
                    apply("B",tuple(unitrows[i:i+p]))
            nz=[i for i in range(col,n) if A[i][col]!=Z]
            assert len(nz)==1
            j,=nz
            power=self.unit.index(self.conj(A[j][col]))
            if power:
                apply('phase',(j,),power)
            if j!=col:
                apply("swap",(j,col))
        assert A==ident(n,m)
        out=list(reversed(undo))
        # Reverse the entire recorded decomposition. This is synthesis
        # on the indicated input subspace, with the other columns free.
        for g in out:
            self.gate(A,g)
        assert A==source
        return out

def gates():
    q=Quadratic(2)
    S=[[O,Z],[Z,J]]
    H=[[O,O],[O,(-1,0)]]
    B=S
    for M in (H,S,H,S):
        B=q.dot(B,M)
    assert [[times(Q(1,2),x) for x in row] for row in B]==q.basis
    q=Quadratic(3)
    F=[[q.unit[i*j%3] for j in range(3)] for i in range(3)]
    D=[[q.unit[i*i%3] if i==j else Z for j in range(3)] for i in range(3)]
    B=D
    for M in (F,D,q.star(F),D):
        B=q.dot(B,M)
    assert [[times(Q(1,3),x) for x in row] for row in B]==q.basis
    assert q.dot(q.basis,q.basis)==[[(-1,0) if (i+j)%3==0 else Z
                                     for j in range(3)] for i in range(3)]
    for p in (2,3):
        # Exact decompositions of ten isometries per alphabet.
        rng=Random(104729+p)
        q=Quadratic(p)
        n=8 if p==2 else 9
        for t in range(10):
            A=ident(n,1+t%n)
            for _ in range(18):
                q.gate(A,("B",tuple(rng.sample(range(n),p)),0))
                q.gate(A,("phase",(rng.randrange(n),),rng.randrange(len(q.unit))))
            q.reduce(A)

def example():
    # (I,J,I,0)^T/2 for c'=(1,1+sqrt(2)). Integers in the matrix are real.
    T=[(1,0),(0,1),(-1,1),(1,1),(1,0),(0,1),(0,0),(0,0)]
    V=[[(Q(x,2),0) for x in row] for row in T]
    q=Quadratic(2)
    ops=q.reduce(V)
    # Act independently on coefficients of 1 and sqrt(2) in the catalyst.
    c=[(1,0),(1,1)]
    actual=[tuple(sum(row[i]*c[i][j] for i in range(2)) for j in range(2)) for row in T]
    assert actual==c+[(2*b,a) for a,b in c]+c+[(0,0)]*2
    # Every input, not just the desired catalyst, has success probability 3/4.
    assert q.dot(q.star(V[:4]),V[:4])==[[(Q(3,4),0),Z],[Z,(Q(3,4),0)]]
    for i,(op,levels,u) in enumerate(ops):
        yield i,op,'r'+'.'.join(map(str,levels)),u

def correction():
    # The polynomial example: A = diag(ones(4,4),1). The input order
    # places the identity summand last. Rows are in units of 1/64.
    rows=[[-5,-5,-5,-5,0],[0,0,0,0,64]]
    for i in range(4):
        for j in range(i):
            rows.append([5*(int(t==i)-int(t==j)) for t in range(5)])
    assert 62**2+12**2+2**2+2**2==4096-4*25
    for i in range(4):
        for a in (62,12,2,2):
            rows.append([a*int(t==i) for t in range(5)])
    M=[[(Q(x,64),0) for x in row] for row in rows]
    assert 1-Q(3,2)+Q(27,64)==Q(-5,64)
    assert all(r[-1]==Z for r in M[2:])
    assert Quadratic(2).dot(Quadratic(2).star(M),M)==ident(5)
    print("Completed 24 by 5 isometry and fixed 1-eigenspace checked.")
    return [(i,*r,64) for i,r in enumerate(rows)]

def enumerate_d(limit=4096):
    # Parametrize d by two sums of two squares. The fourth coordinate
    # is nonzero only when all three-square representations are excluded.
    q=Quadratic(2)
    I=ident(2)
    X=[[Z,O],[O,Z]]
    Y=[[Z,(0,-1)],[J,Z]]
    U=[[O,Z],[Z,(-1,0)]]
    four=[q.tensor(a,b) for a,b in [(X,I),(Y,I),(U,X),(U,Y)]]
    pairs={}
    for a in range(isqrt(limit)+1):
        for b in range(a+1):
            if a*a+b*b<=limit:
                pairs.setdefault(a*a+b*b,(a,b))
    for d in range(2,limit+1):
        if any(d%(j*j)==0 for j in range(2,isqrt(d)+1)):
            continue
        three=next((pairs[d-z*z]+(z,0) for z in range(isqrt(d)+1)
                    if d-z*z in pairs),None)
        assert (three is None)==(d%8==7)
        if three is not None:
            a,b,c,e=coords=three
            M=[[(a,0),(b,c)],[(b,-c),(-a,0)]]
            count=1
        else:
            coords=next(t+pairs[d-r] for r,t in pairs.items() if d-r in pairs)
            M=[[total(times(a,W[i][j]) for a,W in zip(coords,four))
                for j in range(4)] for i in range(4)]
            count=2
        assert sum(a*a for a in coords)==d
        assert M==q.star(M) and total(M[i][i] for i in range(len(M)))==Z
        assert q.dot(M,M)==[[times(d,x) for x in row] for row in ident(len(M))]
        k=d.bit_length()
        assert (1<<(k-1))<d+1<=1<<k
        yield d,*coords,count,k,d+1,2**k,int(d+1==2**k)

if __name__=="__main__":
    gates()
    record("catalyst_circuit","step gate levels i_power",example())
    record("isometry","row c0 c1 c2 c3 c4 denominator",correction())
    record("squarefree","d a b c e min_qubits k success_numerator success_denominator deterministic",enumerate_d())

