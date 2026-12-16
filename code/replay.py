"""Replay a projective direction tree from complex amplitudes in Z[omega].

Pure Python. No Wigner representation, dynamic programming or third-party package.
Input pairs [q,r] for each site specify the symmetric Weyl X^q Z^r
with phase omega^(q.r/2). A syndrome s means eigenvalue omega^(-s).
All probabilities are Fractions. Correct to (1,1,-1)/sqrt(3) when possible.
"""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from pathlib import Path
import csv,sys
from strange import (strange, sq, norm, canon, rotate, add3, fourier, target, label,
                     idx, words, dot)
DATA = Path(__file__).resolve().parents[1]/'data'

def trits(d):
    return ''.join(str(a) for a in d)

def trip(v):
    return tuple(int(c) for c in v)

@lru_cache(None)
def rows(d):
    n=len(d)//2
    i=d.index(1)//2
    assert all(z in (0,1,2) for z in d) and len(d)==2*n
    q,r=list(d[::2]),list(d[1::2])
    # Move the pivot to X using the inverse Fourier on this site if necessary.
    transform=q[i]==0
    if transform:
        assert r[i]==1
        q[i],r[i]=1,0
    assert q[i]==1
    triples=[]
    for y in words(n-1):
        u=list(y[:i]) + [0] + list(y[i:])
        items=[]
        for t in range(3):
            x=[(u[j]+q[j]*t)%3 for j in range(n)]
            if transform:
                basis=[]
                for h in range(3):
                    x[i]=h
                    basis.append((idx(x),-h*t))
            else:
                basis=[(idx(x),0)]
            # Eigenbra on u+tq. The quadratic phase uses 1/2 = 2 in F_3.
            phase=-t*dot(u,r)-2*t*t*dot(q,r)
            items.append((basis,phase))
        triples.append(items)
    return transform,triples

def branch(v,d):
    transform,mat=rows(d)
    out=[[],[],[]]
    for items in mat:
        f=[]
        for basis,e in items:
            z=(0,0)
            for j,h in basis:
                a,b=rotate(v[j],h)
                z=z[0]+a,z[1]+b
            f.append(rotate(z,e))
        for s in range(3):
            out[s].append(add3(f[0],rotate(f[1],-s),rotate(f[2],-2*s)))
    assert sum(norm(a) for a in out)==norm(v)*(9 if transform else 3)
    return out

def correct(v):
    """Return Clifford correction in the order basis, Z phases, permutation."""
    for c,u in enumerate((v,*(fourier(v,t) for t in range(3)))):
        if len({sq(a) for a in u})!=1:continue
        for l,k in product(range(3),repeat=2):
            w=[rotate(z,l*j+k*j*j) for j,z in enumerate(u)]
            for j in range(3):
                r=[w[(i+j)%3] for i in range(3)]
                if r[0]==r[1] and r[2]==(-r[0][0],-r[0][1]):
                    return (c-1,l,k,j)
    return None

def apply_correction(v,params):
    c,l,k,j=params
    assert c in (-1,0,1,2) and all(0<=x<=2 for x in (l,k,j))
    u=v if c==-1 else fourier(v,c)
    w=[rotate(z,l*i+k*i*i) for i,z in enumerate(u)]
    return canon(tuple(w[(i+j)%3] for i in range(3)))

def simulate(n,policy):
    leaves=[]
    def walk(v,path,prob,dirs):
        if len(path)==n-1:
            status=int(prob!=0 and target(v))
            corr=correct(v) if status else None
            if corr:
                assert apply_correction(v,corr)==((1,0),(1,0),(-1,0))
            leaves.append((path,prob,status,corr,dirs,label(canon(v)) if prob else 'zero'))
            return
        d=policy[path]
        assert len(d)==2*(n-len(path))
        children=branch(v,d)
        total=sum(norm(c) for c in children)
        for i,w in enumerate(children):
            p=Q(norm(w),total)*prob if total else Q(0)
            walk(w,path+(i,),p,dirs+[d])
    walk(strange(n),(),Q(1),[])
    assert sum(r[1] for r in leaves)==1 and len(leaves)==3**(n-1)
    return leaves

def read():
    groups={}
    with open(DATA/'protocols.csv',newline='') as fp:
        for r in csv.DictReader(fp):
            key=int(r['copies']),r['schedule']
            s=trip(r['syndrome'][1:])
            assert s not in groups.setdefault(key,{})
            groups[key][s]=r
    assert set(groups)=={(n,c) for n in [4,5,6] for c in ('fixed','adaptive')} | {(6,'reflection-fixed')}
    for (n,mode),rows0 in sorted(groups.items()):
        policy={}
        for s,r in rows0.items():
            ds=[trip(e) for e in r['directions'].split('|')]
            for i,d in enumerate(ds):
                k=s[:i]
                assert policy.setdefault(k,d)==d
        if mode!='adaptive':
            assert all(len({d for s,d in policy.items() if len(s)==i})==1 for i in range(n-1))
        results=simulate(n,policy)
        for s,pr,ok,corr,ds,vec in results:
            r=rows0[s]
            assert Q(int(r['mass']),int(r['denominator']))==pr
            assert int(r['accepted'])==ok
            assert int(r['reflection'])==int(corr is not None)
            assert r['output_ray']==vec
            if ok:
                assert (','.join(map(str,corr)) if corr else 'none')==r['correction']
        P=sum(row[1]*row[2] for row in results)
        R=sum(row[1] for row in results if row[3] is not None)
        goal={(4,'adaptive'):Q(5,8),(5,'adaptive'):Q(5,8),(6,'adaptive'):Q(83,96),
              (4,'fixed'):Q(3,8),(5,'fixed'):Q(3,8),(6,'fixed'):Q(41,96),(6,'reflection-fixed'):Q(5,12)}
        assert P==goal[n,mode]
        if (n,mode)!=(6,'fixed'):
            assert R==P
        print(n,mode,'branches',len(results),'flat',P,'reflection',R)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not disable assertions.')
    read()

