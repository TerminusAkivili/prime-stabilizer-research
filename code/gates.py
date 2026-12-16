"""Small exact checks for the Bell shear, affine switch, and word tests."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations
from records import record

def rank_check(rows,side):
    # Group equal flattening rows. Distinct nonzero rows must be disjoint
    # in column support for the graph of a linear code.
    other=[i for i in range(4) if i not in side]
    supports={}
    for t in rows:
        r=tuple(t[i] for i in side)
        c=tuple(t[i] for i in other)
        supports.setdefault(r,set()).add(c)
    distinct={frozenset(s) for s in supports.values()}
    assert sum(map(len,distinct))==len(set().union(*distinct))
    return len(distinct)

def shears(p):
    F=range(p)
    special=0
    for t in F:
        rows=[((a+t*(a+b))%p,(b-t*(a+b))%p,a,b) for a,b in product(F,repeat=2)]
        assert len({r[:2] for r in rows})==p*p
        # Check one separation per cut up to complements. The diagonal
        # separation never arises for a straight cut of this rectangle.
        assert all(rank_check(rows,[i])==p for i in range(4))
        assert rank_check(rows,[0,1])==p*p
        exponent=int((1+t)%p!=0)+int((1-t)%p!=0)
        assert rank_check(rows,[0,3])==p**exponent
        special+=int(exponent<2)
        for x,j in product(F,repeat=2):
            a,b=rows[j*p+(x-j)%p][:2]
            assert (a+b)%p==x and a==(j+t*x)%p
            assert all((j*z-a*z+t*x*z)%p==0 for z in F)
    assert special==(1 if p==2 else 2)
    return special

def switch(p):
    F=range(p)
    sq=Counter(w*w%p for w in F)
    d=next(x for x in F if not sq[x])
    bits=[]
    for t in F:
        witnesses=[(b,w) for b,w in product(F,repeat=2)
                   if (b*b-b)%p==0 and (w*w-(1+(d-1)*b)*(t*t-d))%p==0]
        assert len(witnesses)==2 and witnesses[0][0]==witnesses[1][0]
        b=witnesses[0][0]
        bits.append(b)
        for a,c in product(F,repeat=2):
            A,D=(a+c)%p,(a-c)%p
            E=(1-2*b)*D%p
            assert (D-(1-2*b)*E)%p==0
            out=((A+E)*pow(2,-1,p)%p,(A-E)*pow(2,-1,p)%p)
            assert out==((a,c) if not b else (c,a))
    useful=sum(x!=y for x,y in product(bits,repeat=2))
    assert 2*useful==p*p-1 and bits.count(0)==(p-1)//2
    # Scratch z may be arbitrary. Errors in the two w-equation gates
    # combine into a single additive shift. Count all distinct predicates.
    count=Counter()
    for shift in F:
        roots=[b for b in F if (b*b-b+shift)%p==0]
        for z,delta in product(F,repeat=2):
            count[sum(sq[((1+(d-1)*b)*z+delta)%p] for b in roots)]+=1
    assert max(count)<=4 and sum(count.values())==p**3
    # For equal b, the output coordinate E and the frequency for nu
    # together distinguish D even when 1-2b vanishes.
    for b,err in product(F,repeat=2):
        images=set()
        for D in F:
            E=((1-2*b)*D+err)%p
            images.add((E,(D-(1-2*b)*E)%p))
        assert len(images)==p
    return [p,d,bits.count(0),useful,p**3,*[count[k] for k in range(5)],p**3]

def second_moments():
    for p in (3,5,7,11,13,17,19,23,29,31):
        F=range(p)
        sq=Counter(w*w%p for w in F)
        for d in [v for v in F if not sq[v]]:
            # Enumerate the second moments for both possibilities for each
            # distribution. The scratch is allowed to take any value.
            roots=[[(b,(1+(d-1)*b)%p) for b in F if (b*b-b-e)%p==0] for e in F]
            sums=[[],[],[],[]]
            for z in F:
                for a,b in product((0,1),repeat=2):
                    ep=F[1:] if a else (0,)
                    de=F[1:] if b else (0,)
                    val=sum(sq[(k*z+v)%p]**2 for e in ep for _,k in roots[e] for v in de)
                    den=4*len(ep)*len(de)
                    assert val*(1<<a)<=den
                    sums[2*a+b].append(Q(val,den))
            yield [p,d,p**3,*map(max,sums)]

def tests():
    # The sign condition is necessary for this choice of tilt.
    a = Q(1,100)
    assert (Q(7,6)+Q(2,3))*(10*a+1)/9-Q(1,6)-5*a*Q(2,3)==Q(13,540)
    # Mean multiplier for the shear proof over the eight zero patterns.
    for g,b,N in ((2,4,9),(1,17,30),(7,1,8)):
        t=1+Q(b,g)
        for flags in product(range(2),repeat=3):
            x=sum(flags)
            useful=Q([0,2,3,3][x],3)
            passed=Q([3,1,0,0][x],3)
            assert 1+Q(g,N)*(t-1)*useful-Q(b,N)*(1-passed)==1
    # Test the five roles by summing over all permutations of a
    # triple's zero pattern, before conditioning on the bucket sizes.
    for a in [Q(1,35),Q(1,20),Q(1,3),Q(4658,10000),Q(1),Q(2)]:
        for f in [Q(1,31),Q(1,2),Q(1)]:
            tau=1+(10*a+1)/(9*f)
            for flags in product(range(2),repeat=3):
                mean=0
                for _,y,z in permutations(flags):
                    test=int(not (y or z))
                    total=5*a*test
                    for gate in range(1,6):
                        marked=(z or (gate==5 and y))
                        total+=(Q(1,2) if gate==2 and z else 1)*(1+int(marked)*f*(tau-1))
                    mean+=total
                assert mean<=6*5*(1+a)

def build():
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        special=shears(p)
        # Injection: the inverse Fourier sum is nonzero at exactly the
        # translated value. The other two error entries only change phase.
        for a,b,z,delta in product(range(p),repeat=4):
            v=(z+a*b+delta)%p
            assert (z-v+a*b+delta)%p==0
        if p>2:
            for x,y in product(range(p),repeat=2):
                u,v=(x+y)%p,(x-y)%p
                assert (u*u-v*v-4*x*y)%p==0
            yield switch(p)+[special]

if __name__=="__main__":
    tests()
    record("switch_checks","p nonsquare zero_bits useful_pairs predicates witnesses0 witnesses1 witnesses2 witnesses3 witnesses4 tagged_data special_shears",build())


    record("switch_moments","p nonsquare predicates max00 max01 max10 max11",second_moments())
