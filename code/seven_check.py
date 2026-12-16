"""Build the C++17 search and verify its full upper-bound table.
The two claimed attaining branches are replayed independently below with
exact real amplitudes. String qubit order runs from least significant to most.
"""
import os, subprocess, tempfile
from itertools import product
from pathlib import Path
from collections import Counter
from records import record

def upper():
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"seven"
        cpp=Path(__file__).with_name("seven.cpp")
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
        out=subprocess.run([str(exe)],check=True,stdout=subprocess.PIPE,text=True).stdout
    counts=Counter()
    rows=[]
    for line in out.splitlines():
        depth,labels,a,d,r,i=line.split()
        counts[int(depth)]+=1
        assert len(labels.split("."))==2**int(depth)
        rows.append((int(depth),"g"+labels,int(a),int(d),int(r),int(i)))
    assert counts=={4:30,3:407,2:719,1:140,0:1}
    assert rows[-1]==(0,'g0',48,48,0,0)
    return rows

def bits(n):
    return list(product((0,1),repeat=n))
words=bits(7)
def act(g,w):
    # Direct tensor product on seven physical input bits.
    y=list(w)
    k=2*int(g[0]=="-")
    for j,o in enumerate(g[1:]):
        if o in "YZ":
            k+=2*w[j]
        if o=="Y":
            k+=1
        if o in "XY":
            y[j]^=1
    assert k%2==0
    return tuple(y),(-1)**(k//2)

def step(g,v):
    # Apply I+g, retaining the common omitted factor 1/2.
    out=dict(v)
    for w,c in v.items():
        y,sgn=act(g,w)
        out[y]+=c*sgn
    return out

def lower():
    arms=[(("+YYZXXII","+IIZIIII","+ZZIIIXX"),(0,5),(1,3,4)),
          (("-YYZXXII","+ZIIZIZI","-XIXIXXI"),(0,1),(2,3,4))]
    summary=[]
    for flip in (False,True):
        first="+ZZZZZZZ" if flip else "-ZZZZZZZ"
        for j,(rest,piv,free) in enumerate(arms):
            generators=("-ZZZZZZZ",)+rest
            for g,h in product(generators,repeat=2):
                for w in words:
                    u,s=act(g,w)
                    v,t=act(h,u)
                    r,x=act(h,w)
                    z,y=act(g,r)
                    assert (v,s*t)==(z,x*y)
            # Columns of 16 times the full projection on symmetric powers,
            # using unnormalized Dicke sums, including the conditional flip.
            states=[]
            for k in range(8):
                v=step(first,{w:int(sum(w)==k) for w in words})
                if flip:
                    v={tuple(1-i for i in w):a for w,a in v.items()}
                for g in rest:
                    v=step(g,v)
                states.append(v)
            lead=6 if flip else 1
            v=states[lead]
            for k,wave in enumerate(states):
                mult=int(k==lead)-int(k==(2 if flip else 5))
                assert all(wave[w]==mult*v[w] for w in words)
            norm=sum(t*t for t in v.values())
            assert norm==256*(2-j)
            # Each pivot word can be taken to zero by a signed stabilizer,
            # so the reference slice is available for every pivot outcome.
            shifts={}
            for take in bits(4):
                key=(0,)*7
                for flag,g in zip(take,generators):
                    if flag:
                        key,_=act(g,key)
                shifts[tuple(key[t] for t in piv)]=take
            assert len(shifts)==4
            extracted=[]
            for s in bits(2):
                slice0={w:t for w,t in v.items() if tuple(w[i] for i in piv)==s}
                assert 4*sum(t*t for t in slice0.values())==norm
                corrected={w:0 for w in words}
                for w,t in slice0.items():
                    for flag,g in zip(shifts[s],generators):
                        if flag:
                            w,h=act(g,w)
                            t*=h
                    corrected[w]+=t
                assert all(corrected[w]==(v[w] if w[piv[0]]+w[piv[1]]==0 else 0)
                           for w in words)
                allowed=[w for w in words if not w[piv[0]] and not w[piv[1]]
                         and all(act(g,w)[1]==1 for g in generators if not {"X","Y"}.intersection(g))]
                assert len(allowed)==8 and all(corrected[w]==0 for w in words if w not in allowed)
                u={tuple(w[t] for t in free):corrected[w] for w in allowed}
                assert len(u)==8
                extracted.append(u)
            assert all(u==extracted[0] for u in extracted)
            if j==0:
                # Map (a,b,c) to (parity,b,c), apply CZ then H on the last two.
                v1={(a^b^c,b,c):t*(-1)**(b*c) for (a,b,c),t in u.items()}
                cc={y:sum(v1[y[0],b,c]*(-1)**(y[1]*b+y[2]*c) for b,c in bits(2))
                    for y in bits(3)}
            else:
                v1={(b^c,a,b):t for (a,b,c),t in u.items()}
                cc={y:sum(v1[y[0],y[1],b]*(-1)**(y[2]*b) for b in (0,1))
                    for y in bits(3)}
            assert cc[0,0,0]!=0
            assert all(cc[a,b,c]==cc[0,0,0]*(-1)**(a*b*c) for a,b,c in bits(3))
            summary.append((first,int(flip),*rest,lead,2 if flip else 5,norm//256,
                            "q"+".".join(str(x+1) for x in piv),
                            "q"+".".join(str(x+1) for x in free),
                            " ".join(str(u[x]) for x in bits(3))))
    return summary

if __name__=="__main__":
    record("seven_bounds","rank group a d re im",upper())
    record("seven_protocol","first flip_all second third fourth positive_weight negative_weight factor pivots free slice",lower())

