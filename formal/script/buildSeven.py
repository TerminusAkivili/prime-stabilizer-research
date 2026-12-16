"""Generate the signed-hyperplane graph and a reduced decision diagram from raw groups.
All sorted group entries are decoded directly. The reduced diagram omits only
identical choices, reorders two outcomes, and merges nodes with identical subtrees.
It never compares scores to prune or to select an optimum.
"""
from pathlib import Path
import itertools as it, collections as co, math, csv,json
from functools import lru_cache
ROOT = Path(__file__).resolve().parents[1]
DATA=ROOT/'frozen/deposit/data'
out=ROOT/'data'
def read(file):
    with open(DATA/(file+'.csv')) as f: return list(csv.DictReader(f))
def group(s):
    return tuple(map(int,s[1:].split('.')))
Z=(0,0,0,0)
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def neg(a):
    return tuple(-x for x in a)
def un(g):
    return g & 16383
def sites(g):
    return tuple(((g>>j)&1)+2*((g>>(7+j))&1) for j in range(7))
def sign(g):
    return g>>14
def ty(g):
    return tuple(sites(g).count(s) for s in [1,3,2])
def main():
    table=read('seven_bounds')
    levels=[{} for _ in range(5)]
    for r in table: levels[int(r['rank'])][group(r['group'])]=tuple(int(r[t]) for t in ('a','d','re','im'))
    import numpy as np
    lab=np.zeros((5040,128),dtype=np.uint16)
    bits=np.arange(128,dtype=np.uint16)[None,:]>>np.arange(7,dtype=np.uint16)[:,None]&1
    perms=np.array(list(it.permutations(range(7))))
    lab[:]=np.array([1<<i for i in range(7)],dtype=np.uint16)@bits[perms]
    def expansion(g):
        x=np.array(g,dtype=np.uint16)
        t=lab[:,x&127] | (lab[:,x>>7&127]<<7) | (x&16384)
        t.sort(axis=1)
        return t
    def key(g): return np.array(sorted(g),dtype=np.uint16).tobytes()
    def orbit(L):
        raw={}
        for g in L:
            for t in expansion(g):
                assert raw.setdefault(t.tobytes(),g)==g
        return raw
    def hypers(g,k):
        span={0:0}
        for x in g:
            if un(x) in span:continue
            bi=len(span)
            span.update({a^un(x):v+bi for a,v in list(span.items())})
        assert len(span)==len(g)==2**k
        for j in range(1,2**k):
            bit=lambda x:(span[un(x)]&j).bit_count()%2
            yield tuple(x for x in g if not bit(x)),tuple(sorted(x^(bit(x)<<14) for x in g))
    gs=orbit(levels[4])
    fixed=co.defaultdict(list)
    for key0,node in gs.items():
        w=tuple(sorted(x&16383 for x in np.frombuffer(key0,np.uint16).tolist()))
        fixed[w].append(node)
    assert len(gs)==35910 and len(fixed)==17955 and all(len(v)==2 for v in fixed.values())
    # Scores are matrices of *all* signed terminal classes
    nodes = [('leaf',Z)]
    def intern(v):
        if v not in nodes: nodes.append(v)
        return nodes.index(v)
    scores=[Z]
    code={g:intern(('leaf',v)) for g,v in levels[4].items()}
    scores.extend([v for _,v in nodes[1:]])
    fixedacts=co.defaultdict(set)
    for wg,children in fixed.items():
        pair=tuple(sorted(code[t] for t in children))
        for v in wg[1:]:
            fixedacts[ty(v)].add(pair)
    edges=[]
    for k in [4,3,2,1]:
        parents=orbit(levels[k-1])
        fam=co.defaultdict(set)
        for g in levels[k]:
            for small,h in hypers(g,k):
                u=parents[key(small)]
                t=gs.get(key(h))
                fam[u].add(tuple(sorted((code[g],code.get(t,0)))))
                edges.append([g,small,h,u,t,k])
        assert set(fam)==set(levels[k-1])
        old=code; code={}
        for g,options in sorted(fam.items()):
            n=code[g]=intern(('node',sorted(options)))
            if n==len(scores): scores.append(levels[k-1][g])
            assert scores[n]==levels[k-1][g]
        print(k,len(gs),len(levels[k]),len(code),len(set(code.values())),len(nodes),flush=True)
        if k==2:
            first={ (ty(g[1]),sign(g[1])):v for g,v in code.items() }
        gs=parents
    A=[]
    for x,y,z in it.product(range(8),repeat=3):
        if not 0<x+y+z<=7:continue
        t=(x,y,z)
        children=tuple(first.get((t,b),0) for b in (0,1))
        F=sorted(fixedacts.get(t,{(0,0)}))
        A.append((t,children,F))
    assert len(A)==119
    dk=set()
    for i,(op,opts) in enumerate(nodes):
        if op=='leaf':dk.add(scores[i]);continue
        for a,b in opts:
            dk.add(add(scores[i],neg(add(scores[a],scores[b]))))
    print(len(edges),'edges',len(nodes),'nodes',len(dk),'increments',sorted(dk))
    print(len(set(tuple(tuple(p) for p in v) for _,_,v in A)),'fixed forms')
    (out/'sevenDag.json').write_text(json.dumps(dict(nodes=nodes,scores=scores,first=A,root=code[(0,)]))+'\n')
    (out/'sevenEdges.json').write_text(json.dumps(edges,separators=(',',':'))+'\n')
if __name__=='__main__':main()
