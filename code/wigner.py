"""Independent integer optimization in discrete phase space for |S>^4.

No complex amplitudes, Clifford simulator, or shared code with strange.py.
The order of the phase coordinates is q1,r1,q2,r2,...; 0,1,2 in each.
Python 3 and NumPy only. Integers never approach signed 64-bit limits.
"""
import itertools as it
import numpy as np
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import csv,sys

def lines(n):
    # Representatives of nonzero phase space vectors modulo negation.
    return tuple((0,)*i+(1,)+u for i in range(2*n)
                 for u in it.product(range(3),repeat=2*n-1-i))

@lru_cache(None)
def fibres(d):
    """An array indexed by syndrome, quotient point and displacement."""
    n = len(d)//2
    h = d.index(1)//2
    a = np.array(d,dtype=np.int64).reshape(n,2)
    dual = np.array((0,1) if a[h,0] else (-1,0))
    # Fill free coordinates in the pivot complement.
    u = np.zeros((9**(n-1),n,2),dtype=np.int64)
    u[:,np.arange(n)!=h,:] = np.array(list(it.product(range(3),repeat=2*n-2)),
                                      dtype=np.int64).reshape(len(u),n-1,2)
    c = (u[:,:,1]*a[:,0]-u[:,:,0]*a[:,1]).sum(axis=1)
    v = np.stack([u.copy() for _ in range(3)])
    v[:,:,h,:] = (np.arange(3)[:,None]-c[None,:])[:,:,None]*dual
    z = (v[:,:,None]+np.arange(3)[None,None,:,None,None]*a) % 3
    index = z.reshape(3,len(u),3,2*n) @ (3**np.arange(2*n)[::-1])
    assert np.array_equal(np.sort(index.ravel()),np.arange(9**n))
    return index

def magic(n):
    r = np.array([-2]+[1]*8,dtype=np.int64)
    ans = np.array([1],dtype=np.int64)
    for _ in range(n):
        ans = np.kron(ans,r)
    assert ans.sum()==6**n and np.abs(ans).sum()==10**n
    return ans

B1 = np.stack([fibres(d)[:,0] for d in lines(1)])
B2 = np.stack([fibres(d) for d in lines(2)])
B3 = np.stack([fibres(d) for d in lines(3)])

@lru_cache(None)
def last(row):
    """Integer mass of successful grandchildren for each possible final line."""
    v = np.asarray(row,dtype=np.int64)
    if v.sum()==0:
        assert not v.any()
        return np.zeros(40,dtype=np.int64)
    w = v[B2].sum(axis=-1)                  # 40 x 3 x 9
    masses = w.sum(axis=-1)
    assert (masses>=0).all() and (masses.sum(axis=-1)==v.sum()).all()
    # All stabilizer measurement probabilities, scaled by the same denominator.
    stats = w[..., B1].sum(axis=-1)         # 40 x 3 x 4 x 3
    assert (stats>=0).all()
    flat = ((3*stats)==masses[:,:,None,None]).all(axis=-1).any(axis=-1)
    novel = (stats.max(axis=(-1,-2)) < masses)
    return (masses * flat * novel).sum(axis=1)

def scores4(wt):
    first = (0,1)*wt + (0,0)*(4-wt)
    after = magic(4)[fibres(first)].sum(axis=-1)
    branches = after[:,B3].sum(axis=-1)
    scores = np.array([last(tuple(w)) for w in branches.reshape(-1,81)])
    scores = scores.reshape(3,364,3,40)
    # Axes in order are first outcome, second line, second outcome, last line.
    fixed = scores.sum(axis=(0,2))
    late = scores.max(axis=3).sum(axis=(0,2))
    early = scores.sum(axis=2).max(axis=(1,2))
    adaptive = scores.max(axis=3).sum(axis=2).max(axis=1)
    summaries = [int(fixed.max()),int(late.max()),int(early.sum()),int(adaptive.sum())]
    print('4',wt, 'fixed, late, early, adaptive', *(str(Q(a,6**4)) for a in summaries),
          'mass',after.sum(axis=1), 'adaptive mass', adaptive,flush=True)
    rows=[]
    # Histograms are over flags of directions, not over inequivalent protocols.
    for label,distribution in [('fixed',fixed),('last_only',late)]:
        for k,c in sorted(Counter(distribution.ravel()).items()):
            rows.append([wt,label,-1,int(k),6**4,c])
    for a in range(3):
        for label,distribution in [('early',scores[a].sum(axis=1).max(axis=1)),
                                   ('adaptive',scores[a].max(axis=2).sum(axis=1))]:
            for k,c in sorted(Counter(distribution.ravel()).items()):
                rows.append([wt,label,a,int(k),int(after[a].sum()),c])
    return rows, summaries

def lower():
    assert last(tuple(magic(2))).max()==0
    # No quotient of three copies yields any nonstabilizer flat in a Pauli basis.
    w = magic(3)[B3].sum(axis=-1)
    assert max(last(tuple(v)).max() for v in w.reshape(-1,81)) == 0

def run():
    lower()
    rows=[]
    results=[]
    for wt in range(1,5):
        r,s = scores4(wt)
        rows.extend(r)
        results.append(s)
    print(last.cache_info())
    best = np.max(results,axis=0)
    print('best',*(str(Q(int(a),6**4)) for a in best))
    return rows

if __name__ == '__main__':
    rows = run()

