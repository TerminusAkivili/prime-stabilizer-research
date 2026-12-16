"""Constructive certificates for all terminal classes, fixed and adaptive choices.

The new data use the table checked by seven_independent.py. A trace-decreasing
branch with zero identically on the input family is irrelevant here.
"""
from collections import defaultdict,Counter
from itertools import combinations,permutations,product
from seven_independent import load_table,orbits,key,ZERO,SIGN,comm,X,psd,np
from records import record

def pivot(h):
    # The X subgroup permutes all assignments to a full-rank pivot set.
    shifts={a&127 for a in h}
    r=len(shifts).bit_length()-1
    pivot=next(t for t in combinations(range(7),r)
               if len({tuple((a>>j)&1 for j in t) for a in shifts})==len(shifts))
    def allowed(w):
        return (all(not (w>>i&1) for i in pivot) and
                all((w&(a>>7)).bit_count()%2==a>>14 for a in h if not a&127))
    zeros=[w for w in range(128) if allowed(w)]
    assert len(zeros)==8
    free=next(f for f in combinations(range(7),3)
              if len({tuple((a>>j)&1 for j in f) for a in zeros})==8)
    return pivot,free,sorted(zeros,key=lambda w:tuple(w>>j&1 for j in free))

def project(h,k):
    # Integer real/imaginary columns of 16 P D_k.
    out=[[0,0] for _ in range(128)]
    for a in h:
        u,z=a&127,(a>>7)&127
        c=(u&z).bit_count()+2*(a>>14)
        for w in range(128):
            if w.bit_count()==k:
                power=(c+2*(z&w).bit_count())%4
                out[w^u][power%2]+=1 if power<2 else -1
    return list(map(tuple,out))

def plus(v,w):
    return v[0]+w[0],v[1]+w[1]

def rot(v,c):
    a,b=v
    return [(a,b),(-b,a),(-a,-b),(b,-a)][c%4]

def affine_permutations():
    for a,b,c in permutations(range(1,8),3):
        if a^b==c:continue
        for d in range(8):
            yield [d^(a if i&4 else 0)^(b if i&2 else 0)^(c if i&1 else 0)
                   for i in range(8)]
AFFINE=list(affine_permutations())
assert len(AFFINE)==1344

def coefficient(i,param):
    x,y,z=(i>>2)&1,(i>>1)&1,i&1
    a,b,c,d,e,f=param
    return a*x+b*y+c*z+2*(d*x*y+e*x*z+f*y*z)

def hadamard(v,mask):
    w=[]
    for j in range(8):
        a=(0,0)
        for k,t in enumerate(v):
            if ((j^k)&mask)==(j^k):
                a=plus(a,rot(t,2*(j&k&mask).bit_count()))
        w.append(a)
    return w

def decoder(g,val):
    # Affine change of coordinates, then an elementary diagonal Clifford,
    # then one or two Hadamards, are sufficient for these slices.
    k=1 if val[0] else 2
    piv,free,indices=pivot(g)
    P=[project(g,w) for w in range(8)]
    assert all(P[j]==[(0,0)]*128 for j in (0,3,4,7))
    for j in (1,2):assert P[j+4]==[rot(v,2) for v in P[j]]
    assert sum(a*a+b*b for a,b in P[k])==16*val[k-1]
    v=[P[k][j] for j in indices]
    assert sum(a*a+b*b for a,b in v)*2**len(piv)==16*val[k-1]
    support={i for i,z in enumerate(v) if z!=(0,0)}
    assert len(support) in (4,5)
    target={0,2,4,7} if len(support)==4 else {0,4,5,6,7}
    for perm in AFFINE:
        if {perm[i] for i in support}!=target:continue
        u=[v[perm.index(j)] for j in range(8)]
        for param in product(range(4),range(4),range(4),range(2),range(2),range(2)):
            w=[rot(t,coefficient(i,param)) for i,t in enumerate(u)]
            if len(target)==4:
                if not all(w[i]==w[0] for i in target):continue
                out=hadamard(w,1)
            else:
                if not all(plus(w[i],w[i])==w[0] for i in target-{0}):continue
                w[7]=rot(w[7],2) # CZ on final pair
                out=hadamard(w,3)
            assert out[0]!=(0,0) and out==[out[0]]*7+[rot(out[0],2)]
            return [k,'q'+'.'.join(str(x+1) for x in piv),'q'+'.'.join(str(x+1) for x in free),
                    ' '.join(str(i) for i in indices),' '.join('%d:%d'%x for x in v),
                    'p'+''.join(map(str,perm)),'d'+''.join(map(str,param)),len(target)]
    raise AssertionError('No decoder found')

def unordered_word(x):
    return ''.join(sorted('IXYZ'[(0,1,3,2)[(x>>i&1)+2*(x>>(7+i)&1)]] for i in range(7)))

def entry(name,h):
    return name+'.'.join(map(str,h))

def run():
    B=load_table()
    G=orbits(B[4])
    schedules=defaultdict(list)
    for raw,rep in G.items():
        signed=tuple(map(int,np.frombuffer(raw,dtype=np.uint16)))
        U=tuple(sorted(a&16383 for a in signed))
        schedules[U].append((signed,rep,B[4][rep]))
    assert len(G)==35910 and len(schedules)==17955
    hist=Counter()
    maxfixed=defaultdict(int)
    for U,rows in schedules.items():
        assert len(rows)==2
        matrix=tuple(sum(r[-1][j] for r in rows) for j in range(4))
        assert matrix in ((16,16,0,0),(32,32,0,0))
        hist[matrix[0]]+=1
        for w in U[1:]:
            f=unordered_word(w)
            maxfixed[f]=max(maxfixed[f],matrix[0])
    assert hist=={16:15120,32:2835}
    decoders=[]
    for h,v in sorted(B[4].items()):
        U=tuple(sorted(a&16383 for a in h))
        partner=next(signed for signed,_,_ in schedules[U] if h!=signed)
        decoders.append([entry('g',h),entry('g',partner),*decoder(h,v)])
    record('seven_decoders','group partner weight pivot free zero_slice amplitudes affine diagonal support',decoders)
    print('Terminal support sizes',Counter(row[-1] for row in decoders))
    # Each row of the backward calculation is attained: check equality
    # on a pair of children and positivity on all other choices.
    hits=0
    for k in range(4,0,-1):
        prev=orbits(B[k-1])
        attained=set()
        for h,v in B[k].items():
            H=np.array(h,np.int32)
            chars={0}
            for row in comm((1<<np.arange(14))[:,None],H[None,:]):
                a=int(row@(1<<np.arange(len(h))))
                chars.update({x^a for x in chars})
            assert len(chars)==len(h)
            for ch in chars-{0}:
                e=ch>>np.arange(len(h))&1
                parent=prev[key(H[e==0])]
                other=G.get(key(H^(SIGN*e)))
                w=B[k].get(other,ZERO)
                val=tuple(t+u for t,u in zip(v,w))
                assert psd(B[k-1][parent],val)
                if B[k-1][parent]==val:attained.add(parent)
        assert attained==B[k-1].keys()
        hits+=len(attained)
        G=prev
    print('Attained parent bounds:',hits,'physical signed leaves:',sum(hist.values())*2)
    signed={(unordered_word(h[1]),h[1]>>14):v for h,v in B[1].items()}
    assert len(signed)==140
    table=[]
    for a in range(8):
        for b in range(8-a):
            for c in range(8-a-b):
                if not a+b+c:continue
                f='I'*(7-a-b-c)+'X'*a+'Y'*b+'Z'*c
                pos=signed.get((f,0),ZERO)
                neg=signed.get((f,1),ZERO)
                u=tuple(v+w for v,w in zip(pos,neg))
                assert u in (ZERO,(32,32,0,0),(48,48,0,0))
                assert (u[0]==48)==(sorted((a,b,c)) in ([0,0,7],[1,2,2],[2,2,2]))
                assert u[0]>=maxfixed[f]
                table.append([f,*pos,*neg,u[0],maxfixed[f]])
    assert Counter(v[-2] for v in table)=={0:40,32:72,48:7}
    print('First choice (adaptive, fixed) by type:',Counter(tuple(v[-2:]) for v in table))
    record('seven_first','word positive_a positive_d positive_re positive_im negative_a negative_d negative_re negative_im adaptive fixed',table)
if __name__=='__main__': run()
