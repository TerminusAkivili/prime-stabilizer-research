"""Independent ball evaluation of the rational rate certificates.

Run with python-flint. The input consists only of the two CSV files and
the manuscript constants. Does not import the grid checker or its knots.
"""
from csv import DictReader
from pathlib import Path
from fractions import Fraction
from flint import ctx, arb, fmpz

if not __debug__:
    raise SystemExit("Enable assertions.")
ctx.prec = 200
data = Path(__file__).resolve().parents[1] / "data"
L2 = arb(2).log()

def root(z):
    return ((1-z)*(1+z)).sqrt()

def loss(x,y):
    a,b=x-y,root(x)-root(y)
    return (a*a+b*b)/2

def log_moment(prob,d):
    return -(prob*((-d).expm1())).log1p()

def entropy_loss(s,b):
    # H(s) - beta H(s/beta), with the log(s) terms cancelled
    return (b-s)*(b-s).log()-(1-s)*(1-s).log()-b*b.log()

def check_one(p, params, kind, margins=None):
    x,u,v,s,b,a,r,lam = map(arb,params)
    assert 0<x<1 and 0<u<1 and 0<v<1 and 0<s<b<1 and a>0
    p = arb(p)
    logp = p.log()
    if kind == "switch":
        assert Fraction(params[5]) >= Fraction(1,35)
        rho = (p-1)*(p+1)/(2*p**2)
        scale = (10*a+1)/9
        mult, sites, ctrl = 2,5,2-1/(u+root(u))
    elif kind == "rates":
        rho,scale = 2/p,a
        mult,sites,ctrl = 1,1,1
    elif kind == "binary":
        rho,scale = 1/p,a
        mult,sites,ctrl = 2,1,1
    else:
        raise ValueError(kind)
    assert scale>0 and 0<rho<1 and r>0 and lam>0
    z = (scale/rho).log1p()
    d = s*z
    e = mult*u*u/(1+root(u))/(u+root(u))*(1-b)*logp-entropy_loss(s,b)
    a1 = log_moment(rho,d)
    bound = (4*rho*(1-rho) if kind != "switch" and 2*rho<1 else 1)
    a2 = rho*d-bound*s**2*(z-1+rho/(rho+scale))**2/(8*(1-s))
    if a1>a2:
        err = a1-r
    else:
        assert a2>a1
        err = a2-r
    c = log_moment(rho,e)-r*ctrl-(2*logp+r)*loss(x,u)/(u+root(u))
    m = (1-v)*r-(2*logp+r)*loss(x,v)
    t = m/((1+v)*(1+a)*sites*L2)-lam
    for value in (err,c,t):
        assert value>arb("1e-12"), (p,kind,x,d,e,err,c,t)
    if margins is not None:
        for exact,shown in zip((err,c,t),margins):
            # Published lower endpoints use at most 16 fractional digits.
            assert exact>=arb(shown) and exact<arb(shown)+arb("1.000001e-16")
    return d,e,err,c,t

def check_files():
    ps = [p for p in range(3,10000) if fmpz(p).is_prime()]
    assert len(ps)==1228
    tables = []
    for kind in ("rates","switch"):
        vals = {}
        with (data/(kind+".csv")).open() as f:
            for p,row in zip(ps,DictReader(f),strict=True):
                assert int(row["p"]) == p
                params=[row[k] for k in "x u v s beta a r_nats lambda_bits".split()]
                margins=[row[k] for k in "error_margin cost_margin source_margin_bits".split()]
                check_one(p,params,kind,margins)
                l = Fraction(params[-1])
                assert p*l == Fraction(row["p_lambda"])
                assert l > (Fraction(11,5000) if kind=="switch" else Fraction(1,64*p))
                vals[p]=l
        tables.append(vals)
        print(kind,len(vals),"verified by Arb at",ctx.prec,"bits")
    left,right = tables
    assert min(max(left[p],right[p]) for p in ps)>Fraction(1,200)
    assert all((right[p]>left[p])==(p>=17) for p in ps)
    print("Single crossover on these grids at p=17")

def constants():
    params = ['.6']*3+['1/18','3/8','2/3']
    d,e,*_=check_one(3,params+['.0246666666667','1/192'],"rates")
    assert e>arb('0.0408')>d and -2*(-d).expm1()>arb('.0755')
    assert arb('.0111')/L2>arb('1/64')
    assert -2*(-arb(3).log()/7).expm1()>arb('.28')>arb('0.4')*L2
    d,e,*_=check_one(2,params+['.02','1/5000'],"binary")
    assert d>arb('.047') and e>arb('.066')
    assert min(log_moment(arb('1/2'),k) for k in (d,e))>arb('.02')
    assert log_moment(arb('1/2'),2*L2/7)>arb('.07')>4*L2/200
    _,_,em,cm,sm=check_one(3,['.644','.76655','.631','.07572','.311','.793','.03945','.007'],"rates")
    assert em>arb('.000065') and cm>arb('.000060') and sm>arb('.000024')
    assert log_moment(arb('3/4'),arb('.0035')*L2)/(3*L2)>arb('.000874')
    for p,row in ((5,".63056 .69544 .623 .0888 .324 .61 .0327"),
                  (7,".6243 .6685 .619 .0956 .3212 .521 .0281"),
                  (11,".617 .644 .614 .1027 .3116 .4254 .0222"),
                  (13,".6146 .637 .61155 .10478 .30695 .3956 .02025")):
        check_one(p,row.split()+["1/200"],"rates")
    for lo,hi,row in (
        (3,3,".6206 .7813 .6042 .12096 .27221 .4658 .047 .0022"),
        (5,13,".605 .69 .597 .15 .321 .466 .058 .0022"),
        (17,31,".565 .68 .55 .227 .345 .49 .093 .005"),
        (37,37,".57 .57 .57 .244 .40 .46 .096 .005")):
        x,u,v,s,b,a,r,lam=map(arb,row.split())
        d,e,*_=check_one(lo,row.split(),"switch")
        rho=(1-1/arb(lo)**2)/2
        A=(10*a+1)/9
        assert d>0 and e>0
        top=2*arb(hi).log()+r
        em=rho*d-(d-s*A/(A+rho))**2/(8-8*s)-r
        cm=log_moment(rho,e)-2*r+(r-top*loss(x,u))/(u+root(u))
        sm=((1-v)*r-top*loss(x,v))/(5*(1+a)*(1+v)*L2)-lam
        assert all(x>arb("1e-6") for x in (em,cm,sm))
    for p,row in ((3,".5956 .7711 .5475 .128"),(5,".6 .6 .6 .145")):
        x,u,v,r=map(arb,row.split())
        rho=arb(p*p-1)/(2*p*p)
        top=2*arb(p).log()+r
        rhs=log_moment(rho,(top-r)*u*u/(1+root(u))/(u+root(u)))
        assert (2*r-rhs)*(u+root(u))+top*loss(x,u)<r
        assert (1-v)*r>top*loss(x,v)+(1+v)*L2/20
    print('Fixed constants, interval endpoints and binary transfer verified.')

if __name__=="__main__":
    constants()
    check_files()
