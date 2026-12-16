"""Recheck the reduction of Pauli flags without importing the search implementation.

Enumerate all second directions and reduce them by canonical signatures.
For the third directions use actual SL(2,3) transformations on pairs of
columns, and a breadth-first orbit traversal with elementary row operations.
This recalculates every second-prefix upper bound in pairs.csv.
"""
from pathlib import Path
from collections import deque,defaultdict
from itertools import product
import csv,numpy as np

DATA=Path(__file__).resolve().parents[1]/'data'
def rows(name):
    with open(DATA/(name+'.csv'),newline='') as f:return list(csv.DictReader(f))
def rays(n):
    return np.array([(0,)*j+(1,)+v for j in range(2*n)
                      for v in product(range(3),repeat=2*n-1-j)],dtype=np.int32)
def vec(row):
    assert row[0]=='v'
    return np.array(list(map(int,row[1:])),dtype=np.int32)

def embed(d,v):
    # Solve both equations for the pivot from scratch by finite enumeration.
    n=len(d)//2
    i=np.flatnonzero(d)[0]
    k=i//2
    w=np.insert(v,[2*k,2*k],0,axis=1)
    assert w.shape==(len(v),len(d))
    done=np.zeros(len(v),dtype=np.int32)
    for t in range(3):
        w[:,i^1]=t
        commutes=((w[:,1::2]@d[0::2]-w[:,0::2]@d[1::2])%3)==0
        done[commutes]+=1
        if t==0:ans=w.copy()
        ans[commutes]=w[commutes]
    assert (done==1).all()
    return ans

def pair_type(n,w,vs):
    d=np.array([0,1]*w+[0,0]*(n-w),dtype=np.int32)
    u=embed(d,vs).reshape(-1,n,2)
    profile=np.full(len(vs),10**9,dtype=np.int64)
    for f,h in product([1,2],range(3)):
        a=(u*f+h*d.reshape(n,2))%3
        tags=np.where(a[:,:w,0]!=0,2+a[:,:w,0],a[:,:w,1])
        label=np.sort(tags,axis=1)@(5**np.arange(w))
        label=label*(n+1)+(a[:,w:]!=0).any(axis=2).sum(axis=1)
        profile=np.minimum(profile,label)
    return set(profile.tolist())

def check_seconds():
    pairs=defaultdict(list)
    for r in rows('pairs'):
        k=int(r['copies']),int(r['weight'])
        if r['syndrome']=='s00':pairs[k].append(vec(r['second']))
    for n in (5,6):
        allr=rays(n-1)
        for w in range(1,n+1):
            assert pair_type(n,w,allr)==pair_type(n,w,np.array(pairs[n,w]))
        print(n,'copies:',n*len(allr),'second directions covered')

# A local site is an ordered pair of three-entry column vectors. Canonicalize
# it by actual local determinant-one matrices, with no cross-product formula.
TRI=np.array(list(product(range(3),repeat=3)),dtype=np.int32)
place=np.array([9,3,1],dtype=np.int32)
def code(x,y):return (x@place)*27+(y@place)
def local_table():
    m=np.arange(729)
    q,r=TRI[m//27],TRI[m%27]
    low=m.copy()
    for a,b,c,d in product(range(3),repeat=4):
        if (a*d-b*c)%3==1:
            low=np.minimum(low,code((a*q+b*r)%3,(c*q+d*r)%3))
    key,compressed=np.unique(low,return_inverse=True)
    assert len(key)==40
    return compressed.astype(np.uint8),q[key],r[key]
LOC,Q,R=local_table()
def generators():
    # Swap, cycle and transvection generate GL(3,3).
    for i in (0,1,2):
        def move(x):
            a,b,c=x.T
            return np.stack(((b,a,c),(c,a,b),((a+b)%3,b,c))[i],axis=1)
        types=LOC[code(move(Q),move(R))]
        perm=move(TRI)@place
        assert len(set(types))==40 and len(set(perm))==27
        yield bytes(types.tolist()+list(range(40,256))),np.argsort(perm)
def build_keys(a,b,c):
    mid=embed(a,b.reshape(1,-1))[0]
    bottom=embed(a,embed(b,c))
    digits=27*((9*a+3*mid+bottom)[:,0::2])+(9*a+3*mid+bottom)[:,1::2]
    return np.sort(LOC[digits],axis=1)
def cover():
    data=rows('triple_classes')
    scores=np.array([int(r['adaptive_mass']) for r in rows('continuations')],dtype=np.int64).reshape(-1,27)
    alltargets=('flat','reflection','either','xi','conjugate')
    phase={(int(r['index']),r['target']):r for r in rows('orbit_values') if int(r['copies'])==6}
    multi=np.array([[list(map(int,phase[i,t]['adaptive_masses'].split()))
                     for t in alltargets] for i in range(234)],dtype=np.int64).transpose(0,2,1)
    full_fixed=np.array([[int(phase[i,t]['fixed_mass']) for t in alltargets]
                         for i in range(234)],dtype=np.int64)
    assert np.array_equal(multi[:,:,0],scores)
    scores=multi
    maps=list(generators())
    # Map (orbit, permutation of the 27 entries) to a short translation table.
    owner={}
    perms={tuple(range(27)):0}
    parent=[tuple(range(27))]
    jumps={}
    def nextperm(i,g):
        if (i,g) in jumps:return jumps[i,g]
        h=tuple(parent[i][p] for p in maps[g][1])
        if h not in perms:
            perms[h]=len(parent)
            parent.append(h)
        jumps[i,g]=perms[h]
        return jumps[i,g]
    for row in data:
        number=int(row['orbit'])
        a,b,c=(vec(row[k]) for k in ('first','second','third'))
        key=bytes(build_keys(a,b,c[None,:])[0])
        assert key not in owner
        owner[key]=number,0
        queue=deque([key])
        patterns={}
        def image(i):
            if i not in patterns:
                patterns[i]=scores[number,list(parent[i])].tobytes()
            return patterns[i]
        while queue:
            k=queue.popleft()
            i,h=owner[k]
            assert i==number
            for g,(sub,_) in enumerate(maps):
                z=bytes(sorted(k.translate(sub)))
                q=nextperm(h,g)
                if z in owner:
                    prev,j=owner[z]
                    assert prev==i and image(j)==image(q)
                else:
                    owner[z]=(i,q)
                    queue.append(z)
    assert len(owner)==318864 and len(data)==234
    fixed=np.array([int(r['fixed_mass']) for r in data],dtype=np.int64)
    assert np.array_equal(fixed,full_fixed[:,0])
    return owner,np.array(parent),scores,full_fixed

def check_triples():
    owner,table,values,fixed=cover()
    third=rays(4)
    rec=defaultdict(list)
    for r in rows('pairs'):
        if r['copies']=='6':rec[int(r['index'])].append(r)
    assert len(rec)==256
    lookup={bytes(x):j for j,x in enumerate(third)}
    reference={(int(r['weight']),r['target']):r for r in rows('phase_bounds')}
    grouped=defaultdict(list)
    for group in rec.values():
        w=int(group[0]['weight'])
        d=np.array([0,1]*w+[0,0]*(6-w),dtype=np.int32)
        e=vec(group[0]['second'])
        keys=build_keys(d,e,third)
        pairs=np.array([owner[bytes(k)] for k in keys])
        fixed_best=fixed[pairs[:,0]].max(axis=0)
        assert fixed_best[0]==int(group[0]['fixed_total'])
        scores=values[pairs[:,0,None],table[pairs[:,1]]].reshape(len(third),9,3,5).sum(axis=2)
        grouped[w].append((fixed_best,scores.max(axis=0).reshape(3,3,5).sum(axis=1)))
        for j,row in enumerate(group):
            idx=lookup[bytes(vec(row['next_direction']))]
            assert int(row['adaptive_mass'])==scores[:,j,0].max()==scores[idx,j,0]
    assert len(reference)==30
    for w,group in grouped.items():
        F=np.stack([u for u,v in group]).max(axis=0)
        A=np.stack([v for u,v in group]).max(axis=0)
        for k,t in enumerate(('flat','reflection','either','xi','conjugate')):
            ref=reference[w,t]
            assert int(ref['fixed_total'])==F[k]
            assert int(ref['adaptive_total'])==A[:,k].sum()
            assert list(A[:,k])==[int(ref['adaptive_mass'+str(j)]) for j in range(3)]
    print('Five target tables reconstructed for six inputs')
    print('6 copies:',len(rec)*len(third),'third directions,',len(owner),'signatures, 234 orbits checked')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not disable assertions.')
    check_seconds()
    check_triples()

