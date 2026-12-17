"""Short witnesses for covering every quotient vector, by strict descent."""
from strange_flags import *

def shrink(o):
    r,w=o.K.shape
    l=len(o.U)
    X=words(l)
    gs=[(-np.eye(w,dtype='int32')%3,-np.eye(r+l,dtype='int32')%3)]+o.gen
    def act(M):
        return val(X@M[r:,r:]%3)
    target=[act(M) for P,M in gs]
    def intact(M):
        return {i for i in range(l) if not M[r:r+i,r+i:].any()}
    cuts=[intact(M) for P,M in gs]
    reps={0} | {x for x,_,_,_ in o.edges}
    # Close local minima by compositions along the initial forest.
    while True:
        b=np.minimum.reduce(target)
        fixed=[int(i) for i in np.flatnonzero(b>=np.arange(len(b))) if i not in reps]
        if not fixed:break
        for a in fixed:
            if b[a]<a: continue
            P=np.eye(w,dtype='int32')
            M=np.eye(r+l,dtype='int32')
            j=a
            while j>=a:
                k=int(o.p[j])
                assert k>=0
                P=P@gs[k][0]%3
                M=M@gs[k][1]%3
                j=target[k][j]
            gs.append((P,M))
            t=act(M)
            target.append(t)
            b=np.minimum(b,t)
            cuts.append(intact(M))
    avail=[[i for i,t in enumerate(cuts) if j in t] for j in range(l)]
    used=Counter()
    def walk(x,i):
        if x!=0:
            for j in avail[i]:
                if target[j][x]<x:
                    used[j]+=1
                    return j
        if i==0:
            assert x in reps
            return -1
        return [walk(x+k*3**(i-1),i-1) for k in range(3)]
    root=walk(0,l)
    keep=sorted(used,key=lambda j:-used[j])
    shift={j:i for i,j in enumerate(keep)}
    def rename(t):
        if isinstance(t,list):return [rename(x) for x in t]
        return shift.get(t,-1)
    return [gs[i] for i in keep],rename(root),sum(used.values())
