"""Produce or check all rate witnesses in data/rates.csv.

python3 rates.py         # compare the file byte-for-byte
python3 rates.py --write # rebuild from the rounded interpolation knots
Use Python 3.10+ with assertions enabled. No external dependencies.
"""
import csv, io, sys, bisect
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
from interval import I

root=Path(__file__).resolve().parents[1]
params='x u v s beta a'.split()
columns = ['p',*params,'r_nats','lambda_bits','error_margin','cost_margin','source_margin_bits','p_lambda']
def y(x):
    return (1-x*x).sqrt()
def H(x):
    return -x*x.log()-(1-x)*(1-x).log()

def bounds(p,X,switch=False):
    x,u,v,s,b,a=map(I,X)
    assert 0<x<1 and 0<u<1 and 0<v<1 and 0<s<b<1 and a>0
    rho=(1-1/I(p*p))/2 if switch else 2/I(p)
    A=(10*a+1)/9 if switch else a
    assert A>0
    if switch:
        assert 35*a > 1  # All saved witnesses are strictly inside the range.
    ell=I(p).log()
    R=lambda d:-(1-rho+rho*(-d).exp()).log()
    L=lambda t:1-x*t-y(x)*y(t)
    d1=s*(1+A/rho).log()
    d2=(2 if switch else 1)*(1-y(u))/(u+y(u))*(1-b)*ell-H(s)+b*H(s/b)
    q=d1-s*A/(A+rho)
    var=rho*(1-rho) if not switch and 2*rho<1 else I(1)/4
    J=R(d1).maximum(rho*d1-var*q*q/(2*(1-s)))
    z=L(u)/(u+y(u))
    m=2-1/(u+y(u)) if switch else 1
    k=5 if switch else 1
    limit=(R(d2)-2*ell*z)/(m+z)
    def margins(r):
        r=I(r)
        return (J-r,R(d2)-m*r-(2*ell+r)*z,
                ((1-v)*r-(2*ell+r)*L(v))/(k*(1+v)*(1+a)*I(2).log()))
    return J.minimum(limit),margins,d1,d2

def constants():
    _,m,d1,d2=bounds(3,['3/5']*3+['1/18','3/8','2/3'])
    assert d2>I('0.0408')>d1
    assert 2*(1-(-d1).exp())>I('0.0755')
    assert I('0.0111')/I(2).log()>I('1/64')
    assert 2*(1-(-I(3).log()/7).exp())>I('0.28')
    assert I('0.28')/4>I(2).log()/10
    _,m,_,_=bounds(3,['.644','.76655','.631','.07572','.311','.793'])
    E,C,V=m('.03945')
    assert E>I('.000065') and C>I('.000060') and V>I('.007024')
    print('Manuscript qutrit lower endpoints',*(z.decimal_down(16) for z in (E,C,V)))
    rate=-(I(1)/4+I(3)/4*(-I(2).log()*I('.007')/2).exp()).log()/(3*I(2).log())
    assert rate>I('0.000874')
    print('Strange lower endpoint',rate.decimal_down(16))

def universal():
    # Row-wise checks for the corollary. For switch intervals evaluate
    # the tangent bound at the lower endpoint and use variance <= 1/4.
    witness = [
        (5, ".63056 .69544 .623 .0888 .324 .61 .0327"),
        (7, ".6243 .6685 .619 .0956 .3212 .521 .0281"),
        (11,".617 .644 .614 .1027 .3116 .4254 .0222"),
        (13,".6146 .637 .61155 .10478 .30695 .3956 .02025")]
    rows=[]
    for p,X in witness:
        x=X.split()
        _,check,*_=bounds(p,x[:-1])
        E,C,V=check(x[-1])
        rows.append([p,E,C,V-I('.005')])
    for lo,hi,params in [
        (3,3,  ".6206 .7813 .6042 .12096 .27221 .4658 .047 .0022"),
        (5,13, ".605 .69 .597 .15 .321 .466 .058 .0022"),
        (17,31,".565 .68 .55 .227 .345 .49 .093 .005"),
        (37,37,".57 .57 .57 .244 .40 .46 .096 .005")]:
        x,u,v,s,b,a,r,lam=map(I,params.split())
        rho=(1-1/I(lo*lo))/2
        assert 35*a > 1
        A=(10*a+1)/9
        d1=s*(1+A/rho).log()
        d2=2*(1-y(u))/(u+y(u))*(1-b)*I(lo).log()-H(s)+b*H(s/b)
        assert d1>0 and d2>0
        R=lambda d:-(1-rho+rho*(-d).exp()).log()
        L=lambda t:1-x*t-y(x)*y(t)
        top=2*I(hi).log()+r
        # For the infinite interval x=u=v, both L terms are exactly zero.
        gap=d1-s*A/(A+rho)
        E=rho*d1-gap*gap/(8*(1-s))-r
        C=R(d2)-(2-1/(u+y(u)))*r-top*L(u)/(u+y(u))
        V=((1-v)*r-top*L(v))/(5*(1+a)*(1+v)*I(2).log())
        rows.append([lo,E,C,V-lam])
    for label,*row in rows:
        assert all(z>0 for z in row)
        print('Universal margins:',label,*[z.decimal_down(12) for z in row])
    # Exact switch without tests or errors
    for p,X in [(3,'.5956 .7711 .5475 .128'),(5,'.6 .6 .6 .145')]:
        x,u,v,r=map(I,X.split())
        rho=(1-1/I(p*p))/2
        ell=I(p).log()
        d=2*(1-y(u))*ell/(u+y(u))
        L=lambda t:1-x*t-y(x)*y(t)
        C=-(1-rho+rho*(-d).exp()).log()-(2-1/(u+y(u)))*r-(2*ell+r)*L(u)/(u+y(u))
        T=((1-v)*r-(2*ell+r)*L(v))/(5*(1+v)*I(2).log())-I('.01')
        assert C>0 and T>0
        print('Exact margins:',p,C.decimal_down(12),T.decimal_down(12))

def primes():
    return [p for p in range(3,10001,2) if all(p%i for i in range(3,isqrt(p)+1,2))]

def rows(switch):
    file = 'switch_knots.csv' if switch else 'knots.csv'
    with open(root/'code'/file,newline='') as fp:
        grid = {int(r['p']):[Q(r[k]) for k in params] for r in csv.DictReader(fp)}
    knots = sorted(grid)
    for p in primes():
        i=bisect.bisect_right(knots,p)
        a,b=knots[i-1:i+1]
        X=[I(((b-p)*v+(p-a)*w)/(b-a)).decimal_down(9) for v,w in zip(grid[a],grid[b])]
        limit,check,_,_=bounds(p,X,switch)
        r=(limit*I('0.999')).decimal_down(13)
        E,C,V=check(r)
        value=(V*I('0.999')).decimal_down(13)
        S=V-I(value)
        assert I(r)>0 and I(value)>(I('.0022') if switch else I('1/64')/p)
        assert all(z>I('1e-12') for z in (E,C,S))
        yield [p,*X,r,value,*(z.decimal_down(16) for z in (E,C,S)),(p*I(value)).decimal_down(13)]

def run(write=False,switch=False):
    assert __debug__, 'Do not disable Python assertions'
    result=list(rows(switch))
    assert len(result)==1228 and result[-1][0]==9973
    fp=io.StringIO()
    writer=csv.writer(fp,lineterminator='\n')
    writer.writerow(columns)
    writer.writerows(result)
    data=fp.getvalue().encode('ascii')
    path=root/'data'/('switch.csv' if switch else 'rates.csv')
    if write:
        path.write_bytes(data)
    assert data==path.read_bytes()
    print('Verified',len(result),'odd primes from 3 to 9973.')
    print('Minimum margins:',*(min(r[i] for r in result) for i in (9,10,11)))
    return result
if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    constants()
    universal()
    left=run('--write' in sys.argv,False)
    right=run('--write' in sys.argv,True)
    assert [r[0] for r in left]==[r[0] for r in right]==primes()
    values=[(max(x[8],y[8]),x[0]) for x,y in zip(left,right)]
    assert min(values)[0]>'0.005'
    print('Minimum of pointwise larger witnesses',min(values))
    print('First switch improvement',next(x[0] for x,y in zip(left,right) if x[8]<y[8]))

