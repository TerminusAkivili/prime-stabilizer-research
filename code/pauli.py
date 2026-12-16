"""Numerical stress tests for the finite-abelian Pauli projections.

Fixed integer amplitude recipes. No random sampling of measurement records.
Uses complex128 FFT arithmetic and a 3e-9 comparison tolerance. Saved numerical
fields are rounded snapshots. This checks instances, not the induction.
"""
import csv, sys, io
from itertools import product
from math import prod, gcd
from functools import lru_cache
from collections import defaultdict
import numpy as np
from records import DATA

TOL=3e-9
def close(x,y):
    assert np.max(np.abs(np.asarray(x)-y))<TOL, (np.max(np.abs(np.asarray(x)-y)),np.shape(x))

@lru_cache(maxsize=30)
def coordinates(dims):
    d=prod(dims)
    X=np.array(list(product(*(range(n) for n in dims))),dtype=int)
    plus=np.ravel_multi_index(((X[None,:,:]+X[:,None,:])%dims).transpose(2,0,1),dims)
    return X,plus

def expect(psi,dims):
    d=prod(dims)
    _,plus=coordinates(dims)
    t=(psi[None,:]*psi[plus].conj()).reshape((d,)+dims)
    return (np.fft.ifftn(t,axes=tuple(range(1,len(dims)+1)))*d).reshape(d,d)

def alpha(psi,dims):
    return (abs(expect(psi,dims))**4).sum()/len(psi)

def examples(dims):
    d=prod(dims)
    j=np.arange(d,dtype=np.int64)
    for name,f in [
        ('dense',((j*j+7*j+11)%19-9)+1j*((j**3+4*j+2)%13-6)),
        ('sparse',np.where(j%3==0,1+1j*(j%5),0)),
        ('point',np.where(j==0,1.,0.)),
        ('uniform',np.ones(d))]:
        yield name,np.asarray(f,dtype=complex)/np.linalg.norm(f)

def sectors(dims,p,axes):
    X,_=coordinates(dims)
    z=X[:,axes]%p
    number=(p,)*len(axes)
    return np.ravel_multi_index(z.T,number),np.array(list(product(range(p),repeat=len(axes))))

def decode(psi,dims,p,axes,j,s):
    # Lift a residue equation to a change of coordinates over Z/(p^r).
    # All indicated axes have equal order. The pivot coefficient is a unit.
    X,_=coordinates(dims)
    pivot=next(axes[t] for t in range(len(j)) if j[t])
    d=dims[pivot]
    assert gcd(j[axes.index(pivot)],d)==1
    values=X[:,axes]@j%d
    keep=(values%p==s)
    Y=X[keep].copy()
    Y[:,pivot]=(values[keep]-s)//p
    out=list(dims)
    out[pivot]//=p
    idx=np.ravel_multi_index(Y.T,tuple(out))
    assert np.array_equal(np.sort(idx),np.arange(len(psi)//p))
    return psi[keep][np.argsort(idx)],tuple(out),keep

def moment(dims,p,axes,name,psi):
    X,_=coordinates(dims)
    n=len(axes)
    N=p**n
    D=len(psi)
    B=expect(psi,dims)
    b=abs(B)**2
    a=(b*b).sum()/D
    close(b.sum(),D)
    if name in ('point','uniform'):
        close(a,1)
    # Symplectic Fourier transform with either sign convention on b.
    C=np.fft.ifftn(b.reshape(dims+dims),axes=tuple(range(len(dims))))
    C=np.fft.fftn(C,axes=tuple(range(len(dims),2*len(dims))))
    close(C.reshape(D,D).T,b)
    labels,Y=sectors(dims,p,axes)
    P=np.bincount(labels,weights=abs(psi)**2,minlength=N)
    A=P@P
    h=np.zeros((N,len(dims)),int)
    h[:,axes]=Y*(np.array(dims)[list(axes)]//p)
    places=np.ravel_multi_index(h.T,dims)
    close(b[0,places].mean(),A)
    close(b[labels==0].sum()/D,A)
    pairs=0.
    for r in h:
        plus=np.ravel_multi_index(((X+r)%dims).T,dims)
        pairs+=(b*b[:,plus]).sum()
    close(pairs/(D*N),(b[labels==0]**2).sum()/D)
    assert pairs/(D*N)<=A+TOL
    likelihood=[]
    fourth=[]
    for j,shift in zip(Y[1:],h[1:]):
        comm=X[:,axes]@j%p==0
        coeff=np.stack([B[comm][:,np.ravel_multi_index(((X+t*shift)%dims).T,dims)]
                        for t in range(p)])
        projections=np.fft.fft(coeff,axis=0)
        for s in range(p):
            out,dout,keep=decode(psi,dims,p,axes,j,s)
            Z=p*np.vdot(out,out).real
            likelihood.append(Z)
            # Directly compute both a physical and a logical conditional statistic.
            val=0.
            if Z>1e-14:
                post=psi*keep/np.sqrt(Z/p)
                logical=out/np.sqrt(Z/p)
                val=alpha(logical,dout)
                close(val,alpha(post,dims))
                close(projections[s],Z*expect(post,dims)[comm])
            val*=Z**4
            close(val,(abs(projections[s])**4).sum()/D)
            fourth.append(val)
    close(np.mean(likelihood),1)
    var=np.var(likelihood)
    close(var,(p-1)*(N*A-1)/(N-1))
    assert np.mean(fourth)<=a+(p+2*p**3)*A+TOL
    return ['x'.join(map(str,dims)),p,n,name,len(likelihood),a,A,var,np.mean(fourth)]

def stopped(dims,p,delta,kind):
    # Integrate over all affine sections. Proportional nonzero equations
    # give the same partition. Every partition has equal multiplicity.
    labels,Y=sectors(dims,p,tuple(range(len(dims))))
    D,N=prod(dims),len(Y)
    F=(Y[1:]@Y.T)%p
    index=np.arange(D,dtype=np.int64)
    if kind=='diffuse':
        psi=(2+(index%5)+1j*((index**2+index)%7-3))
    elif kind=='atom':
        psi=np.ones(D,dtype=complex)
        psi[0]+=np.sqrt(D)/2
    else:
        psi=(1j)**((index+index//2)%4)
    psi=psi/np.linalg.norm(psi)
    P=np.bincount(labels,weights=abs(psi)**2,minlength=N)
    a=alpha(psi,dims)
    B0=P@P
    assert B0<delta<0.25,(dims,p,B0,delta)
    live={tuple(range(N)):1.}
    seen=leaves=level=0
    ref=phys=var=pay=good=massB=sumb=0.
    while live:
        nex=defaultdict(float)
        for S,w in live.items():
            seen+=1
            inds=list(S)
            assert len(S)*p**level==N
            q=P[inds].sum()
            likelihood=p**level*q
            B=p**(2*level)*(P[inds]@P[inds])
            is_good=(.5-1e-12<=likelihood<=1.5+1e-12)
            if not is_good or B>=delta-1e-12:
                leaves+=1
                assert B<=p*p*delta+TOL and likelihood<=1.5*p+TOL
                op=np.isin(labels,inds)
                out=alpha(psi*op/np.sqrt(q),dims) if q>1e-14 else 0.
                ref+=w
                phys+=w*likelihood
                var+=w*(likelihood-1)**2
                massB+=w*B
                pay+=w*likelihood**4*out
                if is_good:
                    assert B/likelihood**2>=4*delta/9-TOL
                    good+=w*likelihood*(1-out)
                continue
            sumb+=w*B
            # The reference process assigns uniform probability to outcomes.
            subs=defaultdict(int)
            ids=np.asarray(inds)
            for row in F[:,inds]:
                if np.all(row==row[0]):
                    continue
                for s in range(p):
                    subs[tuple(ids[row==s])]+=1
            assert len(set(subs.values()))==1
            assert len(subs)==p*(len(S)-1)//(p-1)
            for child in subs:
                nex[child]+=w/len(subs)
        live=nex
        level+=1
    close(ref,1)
    close(phys,1)
    close(massB-B0,(p-1)*sumb)
    assert var<=(p-1)*sumb+TOL
    assert pay<=a+2.25*(p+2*p**3)*sumb+TOL
    return ['x'.join(map(str,dims)),p,kind,seen,leaves,level-1,delta,B0,massB,var,pay,good]

def compare(name,header,rows,fields):
    path=DATA/(name+'.csv')
    rows=list(rows)
    header=header.split()
    if '--write' in sys.argv:
        with path.open('w',newline='') as fp:
            out=csv.writer(fp,lineterminator='\n')
            out.writerow(header)
            for r in rows:
                out.writerow(r[:fields]+[f'{x:.11f}' for x in r[fields:]])
    with path.open() as f:
        reader=csv.reader(f)
        assert next(reader)==header
        listed=list(reader)
        assert len(listed)==len(rows)
        for record,r in zip(listed,rows):
            assert len(r)==len(record)==len(header)
            assert list(map(str,r[:fields]))==record[:fields]
            close(np.array(record[fields:],float),np.array(r[fields:],float))
    print(name,len(rows),'rows checked')

def moments():
    cases=[((4,),2,(0,)),((8,),2,(0,)),((9,),3,(0,)),((25,),5,(0,)),
           ((4,4),2,(0,1)),((4,4,4),2,(0,1,2)),((9,9),3,(0,1)),
           ((2,3),2,(0,)),((2,3),3,(1,)),((4,2,3),2,(0,)),
           ((4,4,3),2,(0,1)),((3,3,2),3,(0,1)),((8,8),2,(0,1)),
           ((5,5),5,(0,1)),((3,3,3),3,(0,1,2))]
    for dims,p,axes in cases:
        for name,psi in examples(dims):
            yield moment(dims,p,axes,name,psi)

def tree():
    for dims,p,d in [((2,)*5,2,.185),((3,)*3,3,.16),((4,)*4,2,.19),
                     ((9,9),3,.212),((5,5),5,.141)]:
        for kind in ('diffuse','atom','phase'):
            yield stopped(dims,p,d,kind)

if __name__=="__main__":
    compare('pauli_moments','dimensions prime clocks input outcomes alpha collision variance fourth',moments(),5)
    compare('pauli_stopping','dimensions prime input sections leaves max_depth threshold initial_collision terminal_B variance fourth good_gap',tree(),6)

