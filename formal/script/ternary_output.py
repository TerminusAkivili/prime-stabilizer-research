"""Emit source certificates with no trust in the generator."""
from strange_flags import *
from ternary_tree import shrink
from pathlib import Path
sys.set_int_max_str_digits(0)
def wide(x):
    return sum(int(a)<<(6*i) for i,a in enumerate(x))
def expdata(x):
    return '0x'+hex(int.from_bytes(x.astype('<u2').tobytes(),'little'))[2:]

def act(P):
    n=len(P)//2
    res=[]
    for i in range(n):
        y=P[:,i*2:i*2+2]
        j=int(np.nonzero(y)[0][0]//2)
        a,b,c,d=map(int,y[j*2:j*2+2].T.flatten())
        assert (a*d-b*c)%3==1
        res.append(j*81+a+3*b+9*c+27*d)
    return res
def natmat(X):
    return list(map(int,val(X)))
def lift(M):
    return list(map(wide,M))
def node(o):
    K,U=o.K,o.U
    D=(coords(K@J(len(K.T)//2)%3).T)
    return f'⟨⟨{lift(K)},{lift(U)},{lift(D)}⟩,⟨'+','.join(map(str,o.fixed))+'⟩,'+expdata(o.adaptive)+'⟩'
def sym(o,P,M):
    r=len(o.K)
    return f'⟨{act(P)},{natmat(M[:r,:r])},{natmat(M[r:,:r])},{natmat(M[r:,r:])}⟩'
def edge(x,P,R,child):
    return f'⟨{x},{act(P)},{natmat(coords(R))},{child.name}⟩'
def cv(z):
    if isinstance(z,list):return '(.fork '+' '.join(map(cv,z))+')'
    if z<0:return '.hit'
    return f'(.cut {z})'

def leaf(o):
    r,w=o.K.shape
    K,U=o.K,o.U
    X=words(r)
    A=X@K%3
    D=X@X.T%3
    W=np.stack([(D==0).astype('int64')-(D==2),(D==1).astype('int64')-(D==2)])
    d=np.array([[0,0],[0,1],[1,0],[1,1],[1,2]],dtype='int32')
    Q=(A[None,:,:]+(d@U)[:,None,:])%3
    P=np.where((Q[:,:,::2]+Q[:,:,1::2])==0,2,-1).prod(axis=-1)
    a,b=W@P.T
    vals=a*a-a*b+b*b
    m=a[:,0]
    assert np.all(m>=0) and not np.any(b[:,0])
    o.adaptive=np.zeros((len(X),5),dtype='int64')
    for i in np.flatnonzero((m>0)&(vals[:,1:]==0).any(axis=1)&~(vals[:,1:]==vals[:,0:1]).any(axis=1)):
        t=vals[i,0]
        l=vals[i,1:].tolist()
        j=l.index(0)
        p=[l[k^j] for k in (1,2,3)]
        if sorted(9*x for x in p)==[t,4*t,4*t]:
            use=[0,1]
        else:
            v=[49*x for x in p]
            assert sorted(v)==[4*t,9*t,36*t]
            k=v.index(9*t)
            use=[0,2,3 if v[(k+1)%3]==4*t else 4]
        o.adaptive[i,use]=3*m[i]
    o.fixed=o.adaptive.sum(0)

def calculate(L):
    n=len(L)
    for r in range(n-1,-1,-1):
        X=words(r)
        for j,o in enumerate(L[r]):
            o.name=f'v{n}_{r}_{j}'
            if r==n-1:
                leaf(o)
                continue
            F=[];A=[]
            for x,P,R,child in o.edges:
                F.append(child.fixed)
                idx=val(words(r+1)@coords(R).T%3)
                A.append(child.adaptive[idx].reshape(3,3**r,5).sum(axis=0))
            o.fixed=np.max(F,axis=0)
            o.adaptive=np.max(A,axis=0)
            transforms=[(P,M,val(X@M[:r,:r].T%3)) for P,M in o.gen]
            # The first direction may depend on the observed syndrome.
            # Add translated witnesses only when needed for attainment.
            while True:
                new=False
                for Q,M,idx in transforms:
                    if np.all(o.adaptive>=o.adaptive[idx]):continue
                    for (x,P,R,child),a in zip(o.edges,A):
                        if np.all(o.adaptive>=a[idx]):continue
                        b=M[:r,:r]
                        t=words(len(o.U))[x]
                        C=np.eye(r+1,dtype='int32')
                        C[:r,:r]=b
                        C[r,:r]=t@M[r:,:r]%3
                        y=int(t@M[r:,r:]%3@3**np.arange(len(t)))
                        S=coords(Q)@P%3
                        T=coords(C)@R%3
                        assert np.array_equal(np.vstack([o.K,words(len(o.U))[y]@o.U])@S%3,T@child.K%3)
                        o.edges.append((y,S,T,child))
                        A.append(a[idx])
                        o.adaptive=np.maximum(o.adaptive,a[idx])
                        new=True
                        if np.all(o.adaptive>=o.adaptive[idx]):break
                if not new:break
            for P,M,idx in transforms:
                assert np.array_equal(o.adaptive,o.adaptive[idx])
    root=L[0][0]
    print(n, root.fixed,root.adaptive,flush=True)
    for r,l in enumerate(L[:-1]):
        print('level',r,len(l),'active edges',sum(bool(c.adaptive.any()) for o in l for *_,c in o.edges),flush=True)

def source(n,r,o):
    h=o.name
    if n==r+1:
        return f'theorem {h}_ok : Verified {n} {r} {h} := .final rfl (by decide +kernel)\n'
    g,t,_=shrink(o)
    gs=',\n'.join(sym(o,P,M) for P,M in g)
    es=',\n'.join(edge(*e) for e in o.edges)
    proofs=''.join(f'(cons {e[-1].name}_ok ' for e in o.edges)+'empty'+')'*len(o.edges)
    return f"""def {h}_g : List Sym := [
{gs}]
def {h}_e : List Edge := [
{es}]
def {h}_c : Cover := {cv(t)}
theorem {h}_ok : Verified {n} {r} {h} :=
  .next (l:={2*(n-r)}) (gs:={h}_g) (es:={h}_e) (c:={h}_c) rfl (by decide)
    (by decide +kernel) {proofs}
"""
def hdr(imp):
    return f"""import {imp}

namespace Ternary.Data
set_option maxHeartbeats 0
set_option maxRecDepth 18000
"""
def emit(n,L,out):
    def dump(tag,lines):
        (out/(tag+'.lean')).write_text(lines+'\nend Ternary.Data\n')
    tag=f'TernaryN{n}'
    prev=tag+'Nodes'
    dump(prev,hdr('TernaryProof')+''.join(f'def {o.name} : Node := {node(o)}\n' for l in L for o in l))
    for r in reversed(range(n)):
        count=13 if r+1==n else 20 if r==4 else 12
        allnames=[]
        for j in range(0,len(L[r]),count):
            name=f'{tag}R{r}B{j//count}'
            allnames.append(name)
            dump(name,hdr(prev)+'\n'.join(source(n,r,o) for o in L[r][j:j+count]))
        if len(allnames)==1:
            prev=allnames[0]
        else:
            prev=f'{tag}R{r}'
            (out/(prev+'.lean')).write_text(''.join(f'import {m}\n' for m in allnames))
    (out/(tag+'.lean')).write_text(f'import {prev}\n#print axioms Ternary.Data.v{n}_0_0_ok\n')
