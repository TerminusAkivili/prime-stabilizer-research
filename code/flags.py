"""Weight, ordered plane and three-plane reductions for n=4,5,6.

The first two normalizations preserve the timing of decisions. The GL(3,3)
reduction is used ONLY to transport the continuation values after all three
syndromes are fixed, and the fixed-measurement score summed over them.
"""
import itertools as it
import numpy as np
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv, sys, time
from wigner import fibres, lines, magic, B3, last

def seconds(n,w):
    """First direction and a covering list of second directions in its quotient."""
    first=(0,1)*w+(0,0)*(n-w)
    cand=set()
    options=((0,0),(0,1),(0,2),(1,0),(2,0))
    for j in it.combinations_with_replacement(options,w):
        if sum(x[0] for x in j)%3: continue
        for b in range(n-w+1):
            f=sum(j,())+(0,1)*b+(0,0)*(n-w-b)
            # Remove the component along the first direction, then delete pivot.
            v=tuple((x-f[1]*y)%3 for x,y in zip(f[2:],first[2:]))
            if any(v):
                cand.add(min(v,tuple((-a)%3 for a in v)))
    return first, sorted(cand)

def lift(d,vs):
    """Symplectic section of d-perp/<d>, with pivot companion supported at i."""
    i=d.index(1)//2
    a=np.array(d,dtype=np.int32).reshape(-1,2)
    dual=np.array((0,1) if a[i,0] else (-1,0))
    out=np.zeros((len(vs),len(a),2),dtype=np.int32)
    out[:,np.arange(len(a))!=i,:]=np.array(vs).reshape(len(vs),-1,2)
    out[:,i,:]=((out[:,:,0]*a[:,1]-out[:,:,1]*a[:,0]).sum(axis=1)%3)[:,None]*dual
    return (out%3).reshape(len(vs),-1)

def keys3(first,second):
    """Sorted local column-pair types of all three-row lifts of these directions."""
    n=len(first)//2
    v=lines(n-2)
    thirds=lift(first,lift(second,v))
    u=np.stack((np.repeat([first],len(v),axis=0),
                np.repeat(lift(first,[second]),len(v),axis=0),thirds),axis=2)
    q,r=u[:,::2,:],u[:,1::2,:]
    assert ((np.cross(q,r).sum(axis=1)%3)==0).all()
    k=site_types(q,r)
    return np.sort(k,axis=-1)

def site_types(q,r):
    # Code zero as 0, proportional nonzero columns by a ternary line code
    # in 1..26, and independent columns by 27 + the oriented cross product.
    b=np.array([9,3,1])
    cross=(np.cross(q,r)%3)@b
    x=np.where((q!=0).any(axis=-1)[...,None],q,r)
    return np.where(cross!=0,27+cross,np.minimum(x@b,((-x)%3)@b)).astype(np.uint8)

@lru_cache(None)
def transformations():
    dig=np.array(list(it.product(range(3),repeat=3)),dtype=np.int32)
    matrices=dig[np.array(list(it.product(range(27),repeat=3)))]
    a,b,c=matrices[:,0],matrices[:,1],matrices[:,2]
    cof=np.stack((np.cross(b,c),np.cross(c,a),np.cross(a,b)),axis=1)%3
    det=(cof[:,0]*a).sum(axis=-1)%3
    M=matrices[det!=0]
    C=cof[det!=0]
    assert len(M)==11232
    # Store action on each column type. For a rank-two site use det(M)M^{-T}.
    P=(M@dig.T%3).transpose(0,2,1)
    Q=(C@dig.T%3).transpose(0,2,1)
    unit=np.array([9,3,1])
    perm=P@unit
    S=np.concatenate([np.minimum(perm,((-P)%3)@unit),27+Q@unit],axis=1).astype(np.uint8)
    # s_current=M s_reference, so table[current] = base[argsort(perm)].
    inverse=np.argsort(perm,axis=-1)
    assert (np.sort(perm,axis=1)==np.arange(27)).all()
    return S,inverse

class Orbits:
    def __init__(self):
        self.table={}
        self.bases=[]
    def lookup(self,key,representative):
        k=bytes(key)
        if k in self.table:
            return self.table[k]
        S,inv=transformations()
        transformed=np.sort(S[:,key],axis=-1)
        i=len(self.bases)
        self.bases.append((representative,k))
        _,inds=np.unique(transformed,axis=0,return_index=True)
        for j in inds:
            self.table[bytes(transformed[j])]=(i,int(j))
        return self.table[k]

def layers(n):
    for w in range(1,n+1):
        first,vs=seconds(n,w)
        for second in vs:
            yield w,first,second

def generate6():
    # Construct the three-step index before computing any value.
    D=Orbits()
    layers6=[]
    for w,first,second in layers(6):
        keys=keys3(first,second)
        unique,indices,inv=np.unique(keys,axis=0,return_index=True,return_inverse=True)
        rec=[]
        for key,j in zip(unique,indices):
            v=lines4[j]
            rec.append(D.lookup(key,(first,second,v)))
        layers6.append((w,first,second,np.array(rec,dtype=np.int32)[inv.reshape(-1)]))
    return D,layers6

lines4=lines(4)


@lru_cache(maxsize=60000)
def score2(buf):
    return last.__wrapped__(np.frombuffer(buf,dtype=np.int64))

def postscore(W):
    """W ... x 729 for preceding syndromes. Also optimize one common flag."""
    shape=W.shape[:-1]
    best=np.zeros(shape,dtype=np.int64)
    fixed=np.zeros((364,40),dtype=np.int64)
    for s in np.ndindex(shape):
        if not W[s].any():continue
        # W(z) = W(-z) initially; use inversion to halve the work.
        neg=tuple((-x)%3 for x in s)
        if neg<s:
            best[s]=best[neg]
            continue
        arr=W[s][B3].sum(axis=-1)
        G=np.stack([score2(a.tobytes()) for a in arr.reshape(-1,81)]).reshape(364,3,40)
        best[s]=G.max(axis=-1).sum(axis=-1).max()
        fixed+=G.sum(axis=1)*(1 if neg==s else 2)
    assert (best<=W.sum(axis=-1)).all() and best.sum()>=fixed.max()
    return best,int(fixed.max())

def residual(dirs):
    n=len(dirs[0])//2
    a=magic(n)
    for d in dirs:
        a=a[...,fibres(d)].sum(axis=-1)
    assert a.sum()==6**n
    return a

def eval6(D,bulk=postscore):
    t=time.time()
    values=[]
    fixed=[]
    for i,(reps,key) in enumerate(D.bases):
        W=residual(reps)
        scores,f=bulk(W)
        values.append(scores.ravel())
        fixed.append(f)
        if i%25==0:print('six-copy orbits',i+1,'/',len(D.bases),round(time.time()-t,1),score2.cache_info(),flush=True)
    return np.array(values),np.array(fixed)

def summarize6(D,tree,values,fixed):
    _,perm=transformations()
    out=[]
    for w,first,second,rec in tree:
        a=values[rec[:,0,None],perm[rec[:,1]]].reshape(-1,3,3,3)
        adj=a.sum(axis=-1)
        active=adj.max(axis=0)
        arg=adj.argmax(axis=0)
        out.append((w,first,second,active,int(fixed[rec[:,0]].max()),arg))
    return out

def summarize5(bulk=postscore):
    out=[]
    for w,first,second in layers(5):
        best,f=bulk(residual((first,second)))
        out.append((w,first,second,best,int(f),None))
    return out

def table(n,out):
    rows=[]
    for w in range(1,n+1):
        subset=[r for r in out if r[0]==w]
        a=np.array([r[3] for r in subset])
        # Condition each second-direction choice only on the first outcome.
        opt=a.sum(axis=-1).max(axis=0)
        fixed=max(r[4] for r in subset)
        denom=6**n
        row=[n,w,len(subset),*map(int,opt),int(opt.sum()),int(fixed),denom]
        rows.append(row)
        print(n,w, 'adaptive', Fraction(sum(row[3:6]),denom),'fixed', Fraction(fixed,denom),
              'adaptive masses',opt,'best second indices',a.sum(axis=-1).argmax(axis=0),flush=True)
    return rows

if __name__=='__main__':
    D,tree=generate6()
    print('classes',len(tree),len(D.bases),len(D.table),flush=True)
    values,fixed=eval6(D)
    out=summarize6(D,tree,values,fixed)
    table(6,out)
    out=summarize5()
    table(5,out)

