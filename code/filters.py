"""Direct p-copy filter checks. Integer and cyclotomic arithmetic, no libm.

For proper supports the listed tests exhaust every subset of the indicated
sizes, including translates. The entries of f on S need not be enumerated:
the proof uses only the two product supports. For full support we evaluate
the Fourier coefficients exactly on specified finite families.
"""
from itertools import combinations, product
from math import comb
from records import record

def sparse(p):
    F=range(p)
    total=0
    for size in range((p+1)//2,p):
        for S in combinations(F,size):
            T=set(S)
            for r in range(2,p):
                tau=(r-1)*pow(r,-1,p)%p
                b=S[0]
                inv=pow(1-tau,-1,p)
                u=[None]*p
                for a in S:
                    j=(b-tau*a)*inv%p
                    assert u[j] is None
                    u[j]=a
                for j in F:
                    if u[j] is None:
                        u[j]=next(a for a in S if (tau*a+(1-tau)*j)%p in T)
                t=[(j-w)*pow(r,-1,p)%p for j,w in enumerate(u)]
                def support(x):
                    entries={(j+h*(x-r))%p for j,h in enumerate(t)}
                    return {y for y in F if all((y+a)%p in T for a in entries)}
                assert support(0)=={0} and not support(r)
                v=support(1)
                assert 0 in v and len(v)<p
                total+=1
    assert total==(p-2)*sum(comb(p,n) for n in range((p+1)//2,p))
    return total

# f(j)=magnitude[j] * omega^phase[j] with integral signed magnitudes.
# A vector of integral coefficients at 1,...,omega^(p-1) vanishes
# exactly when all entries agree, by Phi_p(X)=1+X+...+X^(p-1).
def mask(p,r):
    tau=(r-1)*pow(r,-1,p)%p
    u=list(range(p))
    if tau!=p-1:
        c=pow(1+tau,-1,p)
        u[:2]=[c,tau*c%p]
    elif p>3:
        u[:3]=[1,p-1,3]
    else:
        u[0]=1
    t=tuple((j-w)*pow(r,-1,p)%p for j,w in enumerate(u))
    if p>3:
        v=[(j+h*(1-r))%p for j,h in enumerate(t)]
        assert sorted(u)==sorted(v)
        assert sorted(u)!=list(range(p))
    return t

def products(p,r,t,x,f):
    out=[]
    for y in range(p):
        a,e=1,0
        for j,h in enumerate(t):
            z,b=f[(y+j+h*(x-r))%p]
            a*=z
            e+=b
        out.append((a,e%p))
    return out

def nonzero(p,pairs,k):
    coeff=[0]*p
    for j,(a,e) in enumerate(pairs):
        coeff[(k*j+e)%p]+=a
    return len(set(coeff))>1

def verify(p,f):
    count=0
    for r in range(2,p):
        t=mask(p,r)
        P,Q,Z=(products(p,r,t,x,f) for x in (0,1,r))
        assert len(set(Z))==1 and not nonzero(p,Z,1)
        if p>3:
            assert P==Q
        assert any(nonzero(p,P,k) and nonzero(p,Q,k) for k in range(1,p))
        count+=1
    return count

# The special p=3 calculation uses arbitrary Eisenstein integers a+b omega.
def emul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c-b*d

E=((1,0),(0,1),(-1,-1))
def eisenstein():
    entries=[a for a in product(range(-2,3),repeat=2) if a!=(0,0)]
    count=0
    for b,c in product(entries,repeat=2):
        if b in E and c in E:
            continue # all functions on F_3 have degree at most two
        f=((1,0),b,c)
        def at(x,k):
            A=B=0
            for y in range(3):
                z=E[(k*y)%3]
                for j,h in enumerate(mask(3,2)):
                    z=emul(z,f[(y+j+h*(x-2))%3])
                A+=z[0]
                B+=z[1]
            return A,B
        assert all(at(2,k)==(0,0) for k in (1,2))
        assert any(all(at(x,k)!=(0,0) for x in (0,1)) for k in (1,2))
        count+=1
    assert count==567
    return count

def circuit(p):
    # Independent truth-table check of the two-bit choice used per digit.
    k=p.bit_length()
    allowed=[]
    for digits in product((0,1),repeat=k):
        carry=0
        value=other=0
        for i,d in enumerate(digits):
            s=((p-1)>>i)&1
            possibilities=[(b,u) for b,u in product((0,1),repeat=2)
                           if d+b+carry==s+2*u]
            assert len(possibilities)==1
            b,carry=possibilities[0]
            value+=d<<i
            other+=b<<i
        if not carry:
            assert value+other==p-1
            allowed.append(value)
    assert sorted(allowed)==list(range(p))
    for x,y in product(allowed,repeat=2):
        z=sum((1<<(i+j)) for i in range(k) for j in range(k)
              if (x>>i)&1 and (y>>j)&1)
        assert z==x*y
    return p*p

def cases():
    yield (3,"eisenstein",eisenstein(),1)
    for p in (3,5,7,11,13):
        yield (p,"sparse_support",sparse(p),p-2)
    for p in (5,7):
        # Exhaust flat phases up to a quadratic Clifford multiplier.
        # A reduced phase vanishes at 0,1,2. The only quadratic is zero.
        count=0
        for suffix in product(range(p),repeat=p-3):
            if not any(suffix):
                continue
            phase=(0,0,0)+suffix
            count+=verify(p,[(1,b) for b in phase])
        assert count==(p**(p-3)-1)*(p-2)
        yield (p,"flat_phase",count,p-2)
    for p in (3,5,7,11,13,17,19,23,29,31):
        n=0
        for c in range(p):
            f=[(1+(j==c),(j**3+c*j**2)%p) for j in range(p)]
            n+=verify(p,f)
        yield (p,"unequal_modulus",n,p-2)
    for p in (5,7,11,13,17,19,31,53,127,257):
        yield (p,"digit_product",circuit(p),0)

if __name__=="__main__":
    record("filters","p family instances excluded_points_per_input",cases())

