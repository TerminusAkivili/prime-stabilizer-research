"""Compose the supplied unoptimized three-site Weyl decision games.
There is no payoff-based pruning, sorting of alternatives means only deduplication.
"""
import csv,json,sys
from pathlib import Path
from collections import defaultdict
import numpy as np
p=Path(__file__).resolve().parents[1]; data=p/'data'
if len(sys.argv)>1:
    code=Path(sys.argv[1])
else:code=p/'frozen/deposit/code'
sys.path.insert(0,str(code.resolve()))
import flags
def tern(ds):
    return '|'.join(''.join(map(str,d))for d in ds)
N=[]
index={}
def make(op,ids):
    if op!='L':
        ids=sorted(set(ids) if op=='C' else ids)
        if len(ids)==1:return ids[0]
    key=(op,tuple(map(int,ids)))
    if key not in index:
        index[key]=len(N);N.append(key)
    return index[key]
def choose(xs):return make('C',xs)
def joint(xs):
    assert len(xs)==3
    return make('S',xs)
P={}
for line in (data/'diagram.raw').read_text().splitlines():
    op,*r=line.split();i,*seq=map(int,r)
    if op=='P':
        j,f,*a=seq;P[i,j]=(f,a)
    else:
        assert make(op,seq)==i
assert len(P)==357
D,tree=flags.generate6()
assert len(tree)==256 and len(D.bases)==234
prefix={(int(i),int(j)):'|'.join(r) for i,j,*r in (s.split() for s in (data/'prefix.txt').read_text().splitlines())}
table={}
def upper(n,entry):
    # For each first weight, instead of maximizing, retain the entire menu
    # of continuation games. Second choice is local to the first outcome.
    rows=[]
    for w in range(1,n+1):
        opt=entry[w]
        f=choose([fix for fix,_ in opt])
        a=joint([choose([next3[s] for _,next3 in opt]) for s in range(3)])
        rows.append((f,a))
    table[n]=(choose([x[0] for x in rows]),choose([x[1] for x in rows]),rows)
t=P[3,0];table[3]=(t[0],t[1][0],[])
upper(4,{i:[P[4,i]] for i in range(1,5)})
R=defaultdict(list)
for j,(w,d,e) in enumerate(flags.layers(5)):
    assert prefix[5,j]==tern((d,e))
    f,a=P[5,j];R[w].append((f,[joint(a[i:i+3])for i in (0,3,6)]))
upper(5,R)
for j,(ds,_) in enumerate(D.bases):assert prefix[6,j]==tern(ds)
fix=np.array([P[6,i][0]for i in range(234)])
val=np.array([P[6,i][1]for i in range(234)])
_,perm=flags.transformations()
R=defaultdict(list)
for w,first,sec,rec in tree:
    assert len(rec)==3280
    g=val[rec[:,0,None],perm[rec[:,1]]].reshape(-1,3,3,3)
    fixed=choose(fix[rec[:,0]].tolist())
    def menu(x):
        rows=np.unique(np.sort(x,axis=1),axis=0)
        return choose([joint(tuple(row))for row in rows])
    adaptive=[joint([menu(g[:,s,t,:]) for t in range(3)]) for s in range(3)]
    R[w].append((fixed,adaptive))
upper(6,R)
A=[];size=[]
for op,ids in N:
    if op=='L':
        r,x,y=ids
        A.append([r+x+y,r,x+y,x,y]);size.append(1)
    else:
        A.append(list(map(sum if op=='S' else max,zip(*(A[i]for i in ids)))))
        size.append(sum(size[i] for i in ids))
for n,(f,a,rows) in table.items():
    print(n,A[f],A[a],size[f],size[a])
for r in csv.DictReader(open(code.parent/'data/orbit_values.csv')):
    f,a=P[int(r['copies']),int(r['index'])]
    k=['flat','reflection','either','xi','conjugate'].index(r['target'])
    assert A[f][k]==int(r['fixed_mass'])
    assert [A[t][k]for t in a]==list(map(int,r['adaptive_masses'].split()))
print('Nodes',len(N),'edges',sum(len(xs)for op,xs in N),'maximum arity',max(len(xs)for op,xs in N))
print('Different saturated payoff tuples',len(set(map(tuple,A))))
(data/'strangeDag.json').write_text(json.dumps(dict(nodes=N,roots=table))+'\n')

