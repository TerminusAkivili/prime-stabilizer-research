"""Exhaustive adaptive Pauli measurement recursion, exact Z[omega] arithmetic.

Run: python3 strange.py 
Computes the value for each first weight. See the accompanying conversion
note for the reduction. Input Paulis here are X^a Z^b. The separate replay
program uses symmetric Weyl directions and its own decoding convention.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import gcd, prod
from itertools import product
from pathlib import Path
import csv, json, sys, time

def words(n):
    return tuple(product(range(3), repeat=n))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b)) % 3

def idx(w):
    j = 0
    for d in w:
        j = 3*j + d
    return j

def rotate(z,e):
    a,b = z
    return (z, (-b, a-b), (b-a, -a))[e % 3]

def times(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c-b*d

def sq(z):
    a,b = z
    return a*a-a*b+b*b

def norm(f):
    return sum(map(sq,f))

def canon(f):
    a,b = next(z for z in f if z != (0,0))
    v = tuple(times(z,(a-b,-b)) for z in f)
    d = gcd(*(x for z in v for x in z))
    return tuple((x//d,y//d) for x,y in v)

def add3(z,w,t):
    return z[0]+w[0]+t[0], z[1]+w[1]+t[1]

def fourier(v, chirp):
    return tuple(add3(*(rotate(z, j*r+chirp*r*r) for r,z in enumerate(v)))
                 for j in range(3))

def target(v):
    """flat and nonstabilizer in one of the four stabilizer bases"""
    for u in (v,*(fourier(v,c) for c in range(3))):
        if sq(u[0]) == sq(u[1]) == sq(u[2]) and any(
            z not in {rotate(u[0],t) for t in range(3)} for z in u[1:]):
            return True
    return False

def projective(w):
    return next((x for x in w if x),0) == 1

@lru_cache(None)
def operators(n):
    return tuple((a,b) for a in words(n) for b in words(n) if projective(a+b))

@lru_cache(None)
def measurement(a,b):
    """Three rectangular matrices, as lists of monomials in each row.
    Omit the common normalization. The probability denominator is the
    sum of the three squared norms. Each item is (index,phase mod 3).
    """
    n = len(a)
    if not any(a):
        return tuple(tuple(((idx(w),0),) for w in words(n) if dot(w,b)==s)
                     for s in range(3))
    assert projective(a+b)
    i = a.index(1)
    reps = [u for u in words(n) if u[i]==0]
    def row(s,u):
        return tuple((idx(tuple((r*t+x)%3 for r,x in zip(a,u))),
                      (t*(s-dot(u,b))-(t*(t-1)//2)*dot(a,b))%3)
                     for t in range(3))
    return tuple(tuple(row(s,u) for u in reps) for s in range(3))

def project(v,a,b):
    A = measurement(a,b)
    if not any(a):
        return tuple(tuple(v[row[0][0]] for row in B) for B in A)
    return tuple(tuple(add3(*(rotate(v[i],e) for i,e in row)) for row in B) for B in A)

def strange(n):
    return tuple((prod((0,1,-1)[t] for t in w),0) for w in words(n))

def label(v):
    return ' '.join('%d,%d'%z for z in v)

def gate(op):
    return ''.join(map(str,op[0]))+'|'+''.join(map(str,op[1]))

def decode(g):
    return tuple(tuple(map(int,u)) for u in g.split('|'))

def representative(n,w):
    return ((0,)*n, (1,)*w + (0,)*(n-w))

records = {}
def action(v,n,M):
    children = project(v,*M)
    masses = tuple(map(norm, children))
    tot = sum(masses)
    assert tot == norm(v)*(3 if any(M[0]) else 1)
    vals = tuple(solve(canon(u),n-1)[0] if t else Q(0)
                 for u,t in zip(children,masses))
    return sum(t*c for t,c in zip(masses,vals))/tot, masses, vals

@lru_cache(None)
def solve(v,n):
    if n==1:
        return Q(int(target(v))), None
    best, op = Q(-1), None
    # Test all directions. Retain the first maximizing decision.
    for M in operators(n):
        x = action(v,n,M)[0]
        if x > best:
            best,op = x,M
    records[n,v] = str(best),gate(op)
    return best,op

def run(depth=4):
    rows=[]
    for n in range(1,depth+1):
        start=time.perf_counter()
        v = strange(n)
        if n==1:
            assert not target(v)
            continue
        for w in range(1,n+1):
            M = representative(n,w)
            val,masses,vs = action(v,n,M)
            print('n=%d weight=%d'% (n,w), str(val), masses, list(map(str,vs)), flush=True)
            rows.append([n,w,gate(M),str(val),*masses,*map(str,vs)])
        print('time %.2fs'%(time.perf_counter()-start),solve.cache_info(),len(records))
    return rows

if __name__ == '__main__':
    rows = run(int(sys.argv[1]) if len(sys.argv)>1 else 4)

