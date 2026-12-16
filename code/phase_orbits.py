"""Five exact objectives for the six-input Strange-state calculation.

The spectra are determined from Pauli line probabilities in phase space.
The full list of continuation values is checked in character.cpp using
a different representation. Successful paths are replayed over Z[omega].
"""
import itertools
from fractions import Fraction
from functools import lru_cache
import numpy as np
import flags
from wigner import B1,B2,B3,lines,fibres,magic
from replay import simulate,trits,apply_correction
from records import record
from strange import fourier,rotate,sq,canon
from certificates import common

TARGETS=('flat','reflection','either','xi','conjugate')
# The four directions used below are Z, X, XZ, XZ^2.
LINE_ORDER=[lines(1).index(d) for d in ((0,1),(1,0),(1,1),(1,2))]
BASES=B1[LINE_ORDER]
TYPES=np.array([[0,1,4,4],[0,4,9,36]],dtype=np.int64)

@lru_cache(maxsize=85000)
def tail(buffer):
    v=np.frombuffer(buffer,dtype=np.int64)
    if not v.any():return np.zeros((5,40),dtype=np.int64)
    w=v[B2].sum(axis=-1)
    m=w.sum(axis=-1)
    probs=w[...,BASES].sum(axis=-1)
    assert (m>=0).all() and (probs>=0).all()
    assert np.all(probs.sum(axis=-1)==m[...,None])
    # Twice the squared modulus of the character in each basis.
    norm=3*(probs*probs).sum(axis=-1)-m[...,None]**2
    good=(norm.min(axis=-1)==0)&(norm.max(axis=-1)<2*m*m)
    out=np.zeros((5,40),dtype=np.int64)
    if not good.any():return out
    a=norm[good]
    mm=2*m[good,None]**2
    b=np.sort(a,axis=1)
    R=(9*b==mm*TYPES[0]).all(axis=1)
    T=(49*b==mm*TYPES[1]).all(axis=1)
    assert (R^T).all()
    # Compute permutation signs by the even orbit of (0,9,4,36).
    # Use only 0,1,2,3 in the parity test to avoid any large products.
    h=np.argsort(a,axis=1)
    odd=np.zeros(len(h),dtype=bool)
    for j in range(4):
        for k in range(j):odd^=h[:,k]>h[:,j]
    for k,selected in enumerate((T|R,R,T,T&odd,T&~odd)):
        x=np.zeros_like(m)
        x[good]=m[good]*selected
        out[k]=x.sum(axis=1)
    return out

def last_two(w):
    children=w[B3].sum(axis=-1).reshape(-1,81)
    return np.stack([tail(v.tobytes()) for v in children],axis=1).reshape(5,364,3,40)

def evaluate(W):
    scores=[]
    fixed=np.zeros((5,364,40),dtype=np.int64)
    for v in W.reshape(-1,729):
        if not v.any():
            scores.append(np.zeros(5,dtype=np.int64))
            continue
        G=last_two(v)
        fixed+=G.sum(axis=2)
        scores.append(G.max(axis=3).sum(axis=2).max(axis=1))
    return fixed.max(axis=(1,2)),np.stack(scores,axis=1)

def select_adaptive(layers,obj):
    best=None
    for weight in range(1,7):
        rec=[r for r in layers if r[0]==weight]
        matrix=np.array([r[3].sum(axis=1) for r in rec])
        value=int(matrix.max(axis=0).sum())
        if best is None or value>best[0]:
            best=value,rec,matrix.argmax(axis=0)
    total,records,opts=best
    ans={():records[0][1]}
    for s,index in enumerate(opts):
        _,first,second,arr,_,thirds=records[int(index)]
        ans[(s,)]=second
        state=flags.residual((first,second))[s]
        for t in range(3):
            third=flags.lines4[int(thirds[s,t])]
            ans[s,t]=third
            check=0
            for j,v in enumerate(state[t,fibres(third)].sum(axis=-1)):
                G=last_two(v)[obj]
                i=int(G.max(axis=2).sum(axis=1).argmax())
                ans[s,t,j]=lines(3)[i]
                for u in range(3):
                    ans[s,t,j,u]=lines(2)[int(G[i,u].argmax())]
                check+=int(G[i].max(axis=1).sum())
            assert check==arr[s,t]
    return total,ans

def select_fixed(D,fixed,obj):
    j=int(fixed.argmax())
    prefix=D.bases[j][0]
    W=flags.residual(prefix)
    G=sum(last_two(v)[obj].sum(axis=1) for v in W.reshape(-1,729))
    p,q=np.unravel_index(G.argmax(),G.shape)
    assert G[p,q]==fixed[j]
    return int(fixed[j]),common((*prefix,lines(3)[p],lines(2)[q]))

def root_correction(ray,tag):
    """Conjugation is not used as a correction. Use Clifford gates only."""
    v=tuple(tuple(map(int,t.split(','))) for t in ray.split())
    ref=((7,0),(-3,-8) if tag=='xi' else (5,8),(7,0))
    assert canon(ref)==ref
    for c,u in enumerate([v,*(fourier(v,t) for t in range(3))],-1):
        if len(set(map(sq,u)))!=1:continue
        for l,k in itertools.product(range(3),repeat=2):
            w=[rotate(z,l*j+k*j*j) for j,z in enumerate(u)]
            for j in range(3):
                if canon(tuple(w[(i+j)%3] for i in range(3)))==ref:
                    par=(c,l,k,j)
                    assert apply_correction(v,par)==ref
                    return par
    return None

def make_paths(tag,choice,total,policy):
    rows=[]
    val=0
    for s,prob,flat,corr,ds,vec in simulate(6,policy):
        matches={}
        if flat and corr is None:
            for t in ('xi','conjugate'):
                par=root_correction(vec,t)
                if par is not None:matches[t]=par
            assert len(matches)==1
        accepted=bool(matches) and (tag=='either' or tag in matches)
        if accepted:val+=prob
        orbit=next(iter(matches),'reflection' if corr else 'other')
        correction=','.join(map(str,matches[orbit])) if accepted else 'none'
        rows.append([tag,choice,'s'+trits(s),'|'.join(map(trits,ds)),int(prob*6**6),
                     6**6,orbit,int(accepted),correction,vec])
    assert val==Fraction(total,6**6),(tag,choice,val,total)
    print(tag,choice,val,'accepted',sum(row[7] for row in rows),flush=True)
    return rows

def main():
    D,tree=flags.generate6()
    assert len(D.bases)==234 and len(tree)==256
    # The first copy count is 3. Smaller sizes cannot yield flat magic.
    prefixes=[(3,0,magic(3))]
    for w in range(1,5):
        prefixes.append((4,w,flags.residual(((0,1)*w+(0,0)*(4-w),))))
    for j,(_,d,e) in enumerate(flags.layers(5)):
        prefixes.append((5,j,flags.residual((d,e))))
    results=[]
    entries=[]
    def add(n,j,w):
        fixed,a=evaluate(w)
        if n<6:assert not np.any(fixed[2:]) and not np.any(a[2:])
        for k,tag in enumerate(TARGETS):
            entries.append([n,j,tag,int(fixed[k]),' '.join(map(str,a[k])),6**n])
        return fixed,a
    for n,j,W in prefixes:add(n,j,W)
    for j,(prefix,_) in enumerate(D.bases):
        results.append(add(6,j,flags.residual(prefix)))
        if j%30==0:print('Full objective list, orbit',j,tail.cache_info(),flush=True)
    record('orbit_values','copies index target fixed_mass adaptive_masses denominator',entries)
    assert len(entries)==357*5
    summary=[]
    paths=[]
    for k,tag in enumerate(TARGETS):
        fx=np.array([u[k] for u,v in results])
        vals=np.array([v[k] for u,v in results])
        layers=flags.summarize6(D,tree,vals,fx)
        t=flags.table(6,layers)
        summary.extend([[tag,*r[1:]] for r in t])
        if k>=2:
            fixed,fp=select_fixed(D,fx,k)
            adaptive,ap=select_adaptive(layers,k)
            assert fixed==(6804 if k==2 else 3402)
            assert adaptive==30618
            paths.extend(make_paths(tag,'fixed',fixed,fp))
            paths.extend(make_paths(tag,'adaptive',adaptive,ap))
    record('phase_bounds','target weight choices adaptive_mass0 adaptive_mass1 adaptive_mass2 adaptive_total fixed_total denominator',summary)
    record('phase_protocols','target schedule syndrome directions mass denominator orbit accepted correction output_ray',paths)
if __name__=='__main__':
    main()
