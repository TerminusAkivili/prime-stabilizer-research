"""Recompute the strict printed inequalities directly with Arb ball arithmetic.
This check uses the literal parameters printed in the prime manuscript.
Run with Python 3.12 and python-flint. It does not import a submitted checker.
"""
from flint import ctx, arb
from fractions import Fraction
from pathlib import Path
import sys,csv
if not __debug__: raise SystemExit("Enable assertions")
ctx.prec=256
B=arb
L=B(2).log()
def y(x):return (1-x**2).sqrt()
def H(x):return -x*x.log()-(1-x)*(1-x).log()
def loss(x,u):return 1-x*u-y(x)*y(u)
def R(f,z):return -(1-f+f*(-z).exp()).log()
def criterion(p,q,row,switch,exact=False):
    x,u,v,s,b,a,r,target=map(B,row.split())
    assert B(0)<x<1 and 0<u<1 and 0<v<1 and 0<s<b<1 and r>0 and target>0
    left,right=B(p).log(),B(q).log()
    f=(1-1/B(p)**2)/2 if switch else 2/B(p)
    if switch and not exact:assert 35*a>=1
    c=5 if switch else 1
    t=(10*a+1)/9 if switch else a
    d=s*(1+t/f).log()
    alpha=(1-y(u))/(u+y(u))
    mult=2 if switch else 1
    e=mult*alpha*left if exact else mult*alpha*(1-b)*left-H(s)+b*H(s/b)
    assert e>0
    # Use the left endpoint for the increasing bounds and the right for the losses.
    # For q=p representing the unbounded range, x=u=v and both losses are zero.
    top=2*right+r
    ctrl=2-1/(u+y(u)) if switch else B(1)
    cm=R(f,e)-ctrl*r-top*loss(x,u)/(u+y(u))
    sm=((1-v)*r-top*loss(x,v))/(c*(1+v)*(1+a)*L)-target
    var=4*f*(1-f) if not switch and f*2<1 else B(1)
    alt=f*d-var*(d-s*t/(f+t))**2/(8*(1-s))
    if switch and p!=q:em=alt-r
    else:em=max(alt,R(f,d))-r
    if switch and not exact and p in (3,37) and p==q:
        # The displayed proof explicitly uses the second option here too.
        em=alt-r
    return ([em] if not exact else [])+[cm,sm]
def verify(tag,p,q,row,switch,exact,lower):
    vals=criterion(p,q,row,switch,exact)
    print(tag,p,q,*[v.str(13) for v in vals])
    assert len(lower)==len(vals)
    for actual,claimed in zip(vals,lower):assert actual>B(claimed),(tag,p,q,actual,claimed)
verify('shear',3,3,'.644 .76655 .631 .07572 .311 .793 .03945 .007',False,False,['.000065','.000060','.000024'])
for p,row in ((5,'.63056 .69544 .623 .0888 .324 .61 .0327'),(7,'.6243 .6685 .619 .0956 .3212 .521 .0281'),(11,'.617 .644 .614 .1027 .3116 .4254 .0222'),(13,'.6146 .637 .61155 .10478 .30695 .3956 .02025')):
    verify('shear',p,p,row+' .005',False,False,['0']*3)
for p,q,row in ((3,3,'.6206 .7813 .6042 .12096 .27221 .4658 .047 .0022'),(5,13,'.605 .69 .597 .15 .321 .466 .058 .0022'),(17,31,'.565 .68 .55 .227 .345 .49 .093 .005'),(37,37,'.57 .57 .57 .244 .40 .46 .096 .005')):
    verify('residue',p,q,row,True,False,['.000025','.000025','.000021'])
for p,row in ((3,'.5956 .7711 .5475 .1 .5 0 .128 .01'),(5,'.6 .6 .6 .1 .5 0 .145 .01')):
    verify('exact',p,p,row,True,True,['.00019','.00005'])
if len(sys.argv)>1:
    data=Path(sys.argv[1])/'data'
    primes={n for n in range(3,10000,2) if all(n%k for k in range(2,int(n**0.5)+1))}
    grids=[]
    for name in ('rates','switch'):
        table={}
        for row in csv.DictReader((data/(name+'.csv')).open()):
            p=int(row['p'])
            assert p in primes and p not in table
            pars=' '.join(row[k] for k in 'x u v s beta a r_nats lambda_bits'.split())
            vals=criterion(p,p,pars,name=='switch')
            for actual,key in zip(vals,'error_margin cost_margin source_margin_bits'.split()):
                assert actual>0 and actual>=B(row[key]) and actual<B(row[key])+B('1.00001e-16'), (name,p,key,actual,row[key])
            table[p]=Fraction(row['lambda_bits'])
            assert p*table[p]==Fraction(row['p_lambda'])
        assert set(table)==primes
        print(name,len(table),'all intervals and rates checked')
        grids.append(table)
    a,b=grids
    assert all((a[p]<b[p])==(p>=17) and max(a[p],b[p])>Fraction(1,200) for p in primes)
    print('Crossover at 17, all merged rates strictly greater than 1/200')

