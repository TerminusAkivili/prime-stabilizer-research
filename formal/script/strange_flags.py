"""Build untrusted local equivalence witnesses for all commuting ternary flags.
No graph or integer calculation here is a proof. The Lean checker consumes
explicit changes of basis, never a claim of canonicality.
"""
import numpy as np
import igraph as ig
import time,sys
from functools import lru_cache
from collections import deque, Counter

@lru_cache(None)
def words(r):
    return (np.arange(3**r)[:,None]//3**np.arange(r)%3).astype('int32')
def val(X):
    return X@3**np.arange(X.shape[1])

def J(n):
    return np.kron(np.eye(n,dtype='int32'),np.array([[0,1],[-1,0]],dtype='int32'))

def rref(M):
    A=M.copy()
    i=0
    piv=[]
    for j in range(A.shape[1]):
        a=np.flatnonzero(A[i:,j])
        if not len(a):continue
        k=i+a[0]
        A[[i,k]]=A[[k,i]]
        A[i]=A[i]*A[i,j]%3
        t=A[i].copy()
        A=(A-A[:,j:j+1]*A[i])%3
        A[i]=t
        piv.append(j)
        i+=1
    return A,piv
def section(K):
    r,w=K.shape
    B=J(w//2)
    if r==0:return np.eye(w,dtype='int32')
    R,piv=rref(K@B%3)
    assert len(piv)==r
    H=np.eye(w,dtype='int32')
    H[:,piv]=-R.T
    H=H[[i for i in range(w) if i not in piv]]%3
    _,idx=rref(np.vstack([K,H]).T)
    U=H[[i-r for i in idx[r:]]]
    assert len(U)==w-2*r and (K@B@U.T%3==0).all()
    out=[]
    while len(U):
        x=U[0].copy()
        j=np.flatnonzero(x@B@U.T%3)[0]
        y=U[j]*(x@B@U[j]%3)%3
        U=np.delete(U,[0,j],axis=0)
        U=(U+(U@B@x)[:,None]*y-(U@B@y)[:,None]*x)%3
        out.extend([x,y])
    U=np.array(out)
    assert np.array_equal(U@B@U.T%3,J(len(U)//2)%3)
    return U
def coords(K):
    r,w=K.shape
    A,piv=rref(np.hstack([K,np.eye(r,dtype='int32')]))
    I=np.zeros((w,r),dtype='int32')
    I[piv]=A[:,w:]
    assert np.array_equal(K@I%3,np.eye(r))
    return I
@lru_cache(None)
def base(n):
    A=words(2)[1:]
    x,y=np.nonzero(A@J(1)@A.T%3==1)
    return np.array([(x+8*i,y+8*i) for i in range(n)]).transpose(1,0,2).reshape(2,-1)

def graph(K):
    r,w=K.shape
    n=w//2
    A=words(r)[1:]@K%3
    W=A[:,::2]+3*A[:,1::2]
    i,j=np.nonzero(W)
    a,b=base(n)
    G=ig.Graph(n*8+3**r-1,list(zip(np.r_[a,n*8+i].tolist(),np.r_[b,8*j+W[i,j]-1].tolist())),True)
    colors=[0]*(8*n)+[1]*(3**r-1)
    return G,colors

def canonical(K):
    G,C=graph(K)
    idx=np.array(G.canonical_permutation(color=C))
    q=K.shape[1]*4
    E=np.array(G.get_edgelist(),dtype='int32')
    a,b=np.argsort(idx)[E].T
    key=np.sort(a*len(C)+b).tobytes()
    return key,idx[:q]

def physical(n,g):
    z=g.reshape(n,8)
    assert np.all(z//8==z[:,0:1]//8)
    out=np.zeros((n,2,n,2),dtype='int32')
    for j in range(n):
        out[j,:,z[j,0]//8,:]=words(2)[z[j,[0,2]]%8+1]
    A=out.reshape(2*n,2*n)
    assert ((A@J(n)@A.T-J(n))%3==0).all()
    return A

def gen(K,U,I):
    G,C=graph(K)
    r,w=K.shape
    H=np.vstack([K,U])
    n=w//2
    for g in G.automorphism_group(color=C):
        P=physical(n,np.array(g[:n*8]))
        M=H@P@I%3
        assert (M[:r,r:]==0).all() and np.array_equal(M@H%3,H@P%3)
        yield P,M

def orbs(K,U,I):
    r,w=K.shape
    l=len(U)
    X=words(l)
    sign=val((-X)%3)
    gens=[]
    graph=[]
    for P,M in gen(K,U,I):
        Y=val(X@M[r:,r:]%3)
        if np.array_equal(Y,sign) or np.array_equal(Y,np.arange(len(X))):continue
        graph.append(Y)
        gens.append((P,M))
    adj=np.array([sign]+graph).T.tolist()
    rep=[]
    depth=[0]*len(X)
    pick=[-1]*len(X)
    for x in range(1,len(X)):
        if depth[x]:continue
        rep.append(x)
        depth[x]=1
        queue=deque([x])
        while queue:
            u=queue.popleft()
            for i,y in enumerate(adj[u]):
                if depth[y]:continue
                depth[y]=depth[u]+1
                pick[y]=i
                queue.append(y)
    # Pick points towards a root by using inverse generators.
    out=[]
    for P,M in gens:
        Q=coords(P)
        out.append((Q,np.vstack([K,U])@Q@I%3))
    return out,rep,np.array(depth),np.array(pick)

class Node:
    def __init__(self,K,idx):
        self.K=K
        self.U=section(K)
        self.coords=coords(np.vstack([K,self.U]))
        self.dual=coords(K)
        self.idx=idx
        self.edges=[]
    def link(self,child,x,A,idx):
        n=A.shape[1]//2
        P=physical(n,child.idx[np.argsort(idx)])
        R=A@P@child.dual%3
        assert np.array_equal(R@child.K%3,A@P%3)
        self.edges.append((x,P,R,child))
def compute(n):
    levels=[[Node(np.empty((0,2*n),dtype='int32'),None)]]
    t=time.time()
    for r in range(n-1):
        here=levels[-1]
        nxt={}
        levels.append([])
        for i,node in enumerate(here):
            K,U=node.K,node.U
            gen,rep,d,p=orbs(K,U,node.coords)
            node.gen=gen
            node.d,node.p=d,p
            for x in rep:
                A=np.vstack([K,words(len(U))[x]@U%3])
                key,idx=canonical(A)
                if key not in nxt:
                    child=Node(A,idx)
                    nxt[key]=child
                    levels[-1].append(child)
                node.link(nxt[key],x,A,idx)
        print(n,r,'parents',len(here),'generators',sum(len(o.gen) for o in here),'edges',sum(len(o.edges) for o in here),
              'height',max(max(o.d) for o in here),'children',len(nxt),round(time.time()-t,2),flush=True)
    return levels
