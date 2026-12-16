"""Independent upper-bound test for seven copies.

Computes the projected symmetric columns as integer arrays. The final
Pauli test is a Walsh transform of all position autocorrelations. The
parent inequalities use hyperplanes obtained from physical commutators.
The C++ code is not imported or called. Python 3.10+ and NumPy.
"""
import numpy as np
from itertools import product, permutations, combinations_with_replacement
from collections import defaultdict
from records import DATA
import csv

X=np.arange(128,dtype=np.int32)
F=np.arange(1,16384,dtype=np.int32)
HW=np.array([i.bit_count() for i in range(128)],int)
Z4=np.array([(1,0),(0,1),(-1,0),(0,-1)],np.int32)
SIGN=16384
ZERO=(0,0,0,0)
def sign(a):
    return HW[(a&127)&((a>>7)&127)]+2*(a>>14)

def comm(a,b):
    return HW[((a&(b>>7))^(b&(a>>7)))&127]%2

def row_product(a,b):
    # signed label a*b
    t=(a^b)&16383
    k=(sign(a)+sign(b)+2*HW[((a>>7)&b)&127]-sign(t))%4
    assert np.all(k%2==0)
    return t+k*8192

def stable(gens):
    h=np.array([0],dtype=np.int32)
    for g in gens:
        h=np.concatenate((h,row_product(h,g)))
    return tuple(map(int,np.sort(h)))

def sym_columns():
    # vector index order: input Hamming weight, output word, real/imag
    u=np.zeros((2,128,2),np.int32)
    u[0,:,0]=(HW==1)
    u[1,:,0]=(HW==2)
    return u

def project(v,ops):
    # v has shape (2,128,2). Return all (I+P) v with Pauli P in ops.
    ops=np.asarray(ops)
    y=X[None,:]^(ops[:,None]&127)
    c=Z4[(sign(ops)[:,None]+2*HW[y&((ops[:,None]>>7)&127)])%4]
    a=v[:,y,:].transpose(1,0,2,3)
    r=np.empty_like(a)
    r[:,:,:,0]=a[:,:,:,0]*c[:,None,:,0]-a[:,:,:,1]*c[:,None,:,1]
    r[:,:,:,1]=a[:,:,:,0]*c[:,None,:,1]+a[:,:,:,1]*c[:,None,:,0]
    return r+v[None,:,:,:]

def spectrum(v):
    # All 2^14 Pauli magnitudes, via binary Fourier transform on translations.
    norm=(v*v).sum()
    a=v[X[:,None]^X[None,:]]
    r=a[:,:,0]*v[None,:,0]+a[:,:,1]*v[None,:,1]
    i=a[:,:,0]*v[None,:,1]-a[:,:,1]*v[None,:,0]
    P=np.stack((r,i),axis=2)
    for h in (1,2,4,8,16,32,64):
        block=P.reshape((128,-1,2,h,2))
        u=block[:,:,0].copy()
        w=block[:,:,1].copy()
        block[:,:,0]=u+w
        block[:,:,1]=u-w
    squares=(P.astype(np.int64)**2).sum(axis=2)
    return (np.count_nonzero(squares==norm*norm)==16
            and np.count_nonzero(squares*4==norm*norm)==28*16
            and np.count_nonzero(squares)==29*16)

def twospace(gens):
    # Use low pivots of the core to define the ambient complement.
    # The induced quotient representatives form a binary vector space.
    pivots={}
    for g in gens:
        u=g&16383
        for b,v in sorted(pivots.items()):
            if u&b:
                u^=v
        if u:
            pivots[u&-u]=u
    W=F[(F&sum(pivots))==0]
    for g in gens:
        W=W[comm(W,g)==0]
    assert len(W)==(255 if len(gens)==3 else 1023)
    return W

def extensions(core):
    v=sym_columns()
    for g in core:
        v=project(v,[g])[0]
    W=twospace(core)
    if len(core)==3:
        both=np.concatenate((W,W|SIGN))
        yield core,both,project(v,both)
        return
    # Unique row-reduced pair with respect to least significant pivots.
    for u in W:
        msb=W&-W
        sub=W[(msb>(u&-u)) & ((msb&u)==0) & (comm(W,u)==0)]
        if not len(sub):
            continue
        both=np.concatenate((sub,sub|SIGN))
        for t in (int(u),int(u|SIGN)):
            a=project(v,[t])[0]
            yield core+[t],both,project(a,both)

def cores():
    for sites in combinations_with_replacement(range(8),7):
        a,b,c=[sum(2**j for j,t in enumerate(sites) if t&bit) for bit in (1,2,4)]
        if not a*b*c or any(q.bit_count()%2 for q in (a,b,c)):
            continue
        g=[a|SIGN,b<<7|SIGN,c|c<<7|SIGN]
        if any(comm(x,y) for x,y in product(g,repeat=2)):
            continue
        if a==b==c:
            if row_product(g[0],g[1])==g[2]:
                yield g[:2]
        else:
            yield g

# Orbit expansion, so that no canonicalization algorithm is needed.
PERM=np.array(list(permutations(range(7))))
BITS=(((X[:,None]>>np.arange(7))&1)).astype(np.uint16)
PERMUTED=(BITS[:,PERM]@(1<<np.arange(7,dtype=np.uint16))).T.copy()
def key(g):
    return np.array(sorted(g),dtype=np.uint16).tobytes()

def orbits(groups):
    out={}
    for g in groups:
        u=np.array(g,np.int32)
        h=(PERMUTED[:,u&127]|(PERMUTED[:,(u>>7)&127]<<7)|(u&SIGN).astype(np.uint16))
        h.sort(axis=1)
        for row in h:
            k=row.tobytes()
            assert out.setdefault(k,g)==g
    return out

def leaves(bounds,orbit):
    found=set()
    rank1=set()
    checks=nonzero=line=0
    # Failure witnesses at a physical Pauli rule out the spectrum.
    checked=set()
    tested=defaultdict(int)
    for core in cores():
        tested[len(core)]+=1
        for group,ops,w in extensions(core):
            checks+=len(w)
            assert len(w)==len(ops)
            a,d=w[:,0],w[:,1]
            aa=(a*a).sum(axis=(1,2))
            dd=(d*d).sum(axis=(1,2))
            re=(a*d).sum(axis=(1,2))
            im=(a[:,:,0]*d[:,:,1]-a[:,:,1]*d[:,:,0]).sum(axis=1)
            nonzero+=int(np.sum(aa+dd>0))
            for j in np.flatnonzero(((aa+dd)>0)&(aa*dd==re*re+im*im)):
                line+=1
                H=stable(group+[int(ops[j])])
                if H in rank1:
                    continue
                rank1.add(H)
                # conjugate global phase is irrelevant for the spectrum
                sample=w[j,0] if aa[j]>0 else w[j,1]
                if not spectrum(sample):
                    continue
                checked.add(H)
                g=orbit[key(H)]
                assert tuple(16*t for t in bounds[g])==(aa[j],dd[j],re[j],im[j])
                found.add(g)
    counts=(tested[2],tested[3],checks,nonzero,line,len(rank1),len(checked),len(found))
    print("Independent terminal counts",counts,flush=True)
    assert counts==(2,69,730830,373204,10902,10644,816,30)
    assert found==bounds.keys()

def psd(a,b):
    x,y,r,i=[u-v for u,v in zip(a,b)]
    return x>=0 and y>=0 and x*y>=r*r+i*i

def load_table():
    B=[{} for _ in range(5)]
    with open(DATA/'seven_bounds.csv') as f:
        for row in csv.DictReader(f):
            k=int(row['rank'])
            assert row['group'][0]=='g'
            g=tuple(map(int,row['group'][1:].split('.')))
            val=tuple(int(row[h]) for h in ('a','d','re','im'))
            assert len(g)==2**k and g[0]==0 and g not in B[k] and psd(val,ZERO)
            assert len(set(u&16383 for u in g))==len(g)
            a=np.array(g,np.int32)
            assert set(row_product(a[:,None],a[None,:]).flat)==set(g)
            B[k][g]=val
    assert list(map(len,B))==[1,140,719,407,30]
    return B

def parents(B):
    # All characters of a signed commuting label group are obtained by
    # commutation against physical labels, including the trivial character.
    # Generate with 14 standard coordinate labels and close under XOR.
    G=orbits(B[4])
    leaves(B[4],G)
    for k in range(4,0,-1):
        prev=orbits(B[k-1])
        sums=defaultdict(set)
        for h,v in B[k].items():
            H=np.array(h,np.int32)
            masks={0}
            for row in comm((1<<np.arange(14))[:,None],H[None,:]):
                a=int(row@(1<<np.arange(len(h))))
                masks.update({x^a for x in masks})
            assert len(masks)==len(h)
            for m in masks-{0}:
                flags=((m>>np.arange(len(h)))&1)
                parent=prev[key(H[flags==0])]
                mate=G.get(key(H^(SIGN*flags)))
                w=B[k].get(mate,ZERO)
                u=tuple(a+b for a,b in zip(v,w))
                assert psd(B[k-1][parent],u)
                sums[parent].add(u)
        assert sums.keys()==B[k-1].keys()
        assert all(B[k-1][h] in S for h,S in sums.items())
        print("parent rank",k-1,len(prev),"signed groups",len(sums),"classes",
              sum(map(len,sums.values())),"distinct class-matrix pairs",flush=True)
        G=prev
    assert B[0][(0,)]==(48,48,0,0)
    print("Independent upper bound verified.")
if __name__=="__main__":
    parents(load_table())

