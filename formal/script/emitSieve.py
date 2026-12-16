"""Hints for the signed-group sieve. The Lean side recreates candidate
groups, evaluates the two-column test and checks every exclusion witness.
This program chooses hints and section bases. No matrix values are emitted.
"""
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement as cwr,permutations
from functools import lru_cache
import csv
root=Path(__file__).resolve().parents[1]
rows=list(csv.DictReader(open(root/'frozen/deposit/data/seven_bounds.csv')))
G=[tuple(map(int,r['group'][1:].split('.'))) for r in rows if r['rank']=='4']
assert len(G)==30
SIGN=16384
U=SIGN-1
def wt(x):return x.bit_count()
def phase(x):return wt(x&(x>>7)&127)+2*(x>>14)
def comm(a,b):return 0==(wt((a&(b>>7))&127)+wt((b&(a>>7))&127))%2
def mul(a,b):
    c=(a^b)&U
    n=(phase(a)+phase(b)+2*wt((a&(b>>7))&127)-phase(c))%4
    # For a Hermitian product the parity is even. The formula is also
    # called on commuting words not including signs.
    assert n%2==0
    return c+n*8192
def span(B):
    g=[0]
    for b in B:g+=[mul(a,b)for a in g]
    return tuple(g)
def xspan(B):
    g=[0]
    for b in B:g+=[a^b for a in g]
    return g
def section(B):
    seen={a&U for a in span(B)}
    got=[]
    for i in range(1,16384):
        if i in seen or not all(comm(a,i) for a in B):continue
        got.append(i)
        seen|={a^i for a in seen}
        if len(got)==8:break
    assert len(got)==8 and len(seen)==2048
    return got
def elem(a):
    x=a&127
    z=(a>>7)&127
    m=wt(x)
    u=wt(x&z)
    v=wt(z)-u
    d=m-2*u
    e=7-m-2*v
    v2=lambda d,m:(d*d-m)//2
    A,D,T={0:(e,v2(e,7),0),1:(0,0,d*e),2:(d,d*e,0),3:(0,0,v2(d,3)),4:(0,v2(d,4),0)}.get(m,(0,0,0))
    r,i=[(1,0),(0,1),(-1,0),(0,-1)][phase(a)%4]
    return A*r,D*r,T*r,T*i
E=list(map(elem,range(32768)))
def gram(g):return tuple(map(sum,zip(*(E[x]for x in g))))
def cores():
    for sites in cwr(range(8),7):
        a,b,c=[sum(2**j for j,t in enumerate(sites) if t&bit) for bit in (1,2,4)]
        if a*b*c and all(wt(k)%2==0 for k in (a,b,c,a&b,a&c,b&c)) and not a==b==c:
            yield (a|SIGN,(b<<7)|SIGN,129*c|SIGN)
def permutations_of_G():
    out={}
    for P in permutations(range(7)):
        tr=[sum(1<<P[j] for j in range(7) if w>>j&1) for w in range(128)]
        idx=sum(a<<(3*j)for j,a in enumerate(P))
        for k,g in enumerate(G):
            h=tuple(sorted((u&SIGN)|tr[u&127]|tr[(u>>7)&127]<<7 for u in g))
            out[h]=SIGN+32*idx+k
    assert len(out)==35910
    return out
orbits=permutations_of_G()
probes=sorted(range(1,16384),key=lambda a:wt((a|a>>7)&127))
stats=Counter()
@lru_cache(None)
def witness(B):
    g=span(B)
    a,d,r,i=gram(g)
    assert a>=0 and d>=0 and r*r+i*i<=a*d
    if not a+d or a*d!=r*r+i*i:
        stats['zero' if not a+d else 'rank2']+=1
        return 0
    gh=tuple(sorted(g))
    if gh in orbits:
        stats['hit']+=1
        return orbits[gh]
    j=0 if a else 1
    s=a+d if not a*d else a
    for q in probes:
        if not all(comm(x,q)for x in B) or any((x&U)==q for x in g):continue
        t=sum(E[mul(x,q)][j]for x in g)
        if t and 2*abs(t)!=s:
            stats['bad']+=1
            return q
    raise ArithmeticError(B)
def pair(z):
    return (z&1)+(z&2)*64
def row2(a,b,c,d,t):
    e=a^b^c^d
    if e<d:return None
    u=sum(pair(x&3)<<j for j,x in enumerate([0,a,b,c,d,e,t]))
    v=sum(pair(x>>2)<<j for j,x in enumerate([0,a,b,c,d,e,t]))
    if u and v and u!=v and comm(u,v):return (u,v)
def superrows(first):
    for a,b,c,d in cwr(range(first,16),4):
        if a!=first:break
        for t in (0,4,8,12,9):
            w=row2(a,b,c,d,t)
            if w:yield w
def emit():
    cs=list(cores())
    assert len(cs)==69
    data=[]
    for core in cs:
        B=section(core)
        hs=[witness(core+(u+s,)) for u in xspan(B)[1:] for s in (0,SIGN)]
        data.append((B,hs))
    print('rank three',stats,flush=True)
    stats.clear()
    data2=[]
    for a in range(16):
        raw=list(superrows(a))
        hints=[witness((SIGN+63,SIGN+63*128,u+s,v+t)) for u,v in raw for s in (0,SIGN) for t in (0,SIGN)]
        data2.append(hints)
        print(a,len(raw),flush=True)
    print('rank two',stats,flush=True)
    with open(root/'lean/SevenHints.lean','w') as f:
        L=lambda *a: print(*a,file=f)
        L('''/- Section bases and exclusion or permutation witnesses.
Zero entries supply no evidence. Rejection must be checked independently. -/
import SevenSieve
namespace SevenHints
open SevenSieve
set_option maxRecDepth 100000
set_option maxHeartbeats 0''')
        def chunks(name,hs):
            groups=[]
            for j in range(0,len(hs),64):
                lab=f'{name}_{j//64}'
                L(f'def {lab} : List Nat := {hs[j:j+64]}')
                groups.append(lab)
            L(f'def {name} : List Nat := [{",".join(groups)}].flatten')
        for i,(B,H) in enumerate(data):
            L(f'def c{i} : List Nat := {list(cs[i])}')
            chunks(f'h{i}',H)
            L(f'def r{i} : Hints := ⟨{B},h{i}⟩')
        for i,H in enumerate(data2):chunks(f't{i}',H)
        L('def core3 : List (List Nat) := ['+','.join(f'c{i}'for i in range(69))+']')
        L('def all3 : List Hints := ['+','.join(f'r{i}'for i in range(69))+']')
        L('def all2 : List (List Nat) := ['+','.join(f't{i}'for i in range(16))+']')
        L('end SevenHints')
if __name__=='__main__':emit()
