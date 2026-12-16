"""Integer intervals on a 10^-36 grid. Python standard library only.

Neither libm nor floating point is used. The constructor accepts an integer,
a Fraction or a rational string. All rounding is outwards. The two elementary
series below are evaluated only at nonnegative arguments.
"""
from fractions import Fraction
from math import isqrt
from functools import lru_cache

D = 10**36
def up(n,d):
    return -((-n)//d)

class I:
    __slots__ = ('lo','hi')
    def __init__(self,x,high=None):
        if high is not None:
            self.lo,self.hi = x,high
        elif isinstance(x,I):
            self.lo,self.hi = x.lo,x.hi
        elif type(x)==int:
            self.lo=self.hi=D*x
        else:
            assert type(x) in (str,Fraction)
            q = Fraction(x)*D
            self.lo,self.hi = q.numerator//q.denominator,up(q.numerator,q.denominator)
        assert self.lo<=self.hi
    def __add__(self,y):
        y=I(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,y):
        return self+-I(y)
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        y=I(y)
        z=(self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi)
        return I(min(z)//D,up(max(z),D))
    __rmul__=__mul__
    def inv(self):
        assert self.lo>0 or self.hi<0
        return I((D*D)//self.hi,up(D*D,self.lo))
    def __truediv__(self,y):
        return self*I(y).inv()
    def __rtruediv__(self,y):
        return self.inv()*y
    def __lt__(self,y):
        return self.hi<I(y).lo
    def __gt__(self,y):
        return self.lo>I(y).hi
    def sqrt(self):
        assert self.lo>=0
        return I(isqrt(D*self.lo),isqrt(D*self.hi)+1)
    def log(self):
        assert self.lo>0
        return I(log_end(self.lo).lo,log_end(self.hi).hi)
    def exp(self):
        return I(exp_end(self.lo).lo,exp_end(self.hi).hi)
    def minimum(self,y):
        y=I(y)
        return I(min(self.lo,y.lo),min(self.hi,y.hi))
    def maximum(self,y):
        y=I(y)
        return I(max(self.lo,y.lo),max(self.hi,y.hi))
    def decimal_down(self,places):
        assert 0<=places<=36 and self.lo>=0
        a = self.lo//10**(36-places)
        w,r = divmod(a,10**places)
        return f'{w}.{r:0{places}d}'
    def __repr__(self):
        return '[%d,%d] / 10^36'%(self.lo,self.hi)

# For 1 <= n/d <= 2, log(n/d) = 2*(t+t^3/3+...), t=(n-d)/(n+d).
# After k=0..47 the omitted part is <= 2*(1/3)^97/(97*(1-1/9)) < 1/D.
assert 18*D < 8*97*3**97
def log_small(n,d):
    assert d<=n<=2*d
    a,b=(n-d)*D,n+d
    lo,hi=a//b,up(a,b)
    l2,h2=lo*lo//D,up(hi*hi,D)
    L=H=0
    for i in range(1,97,2):
        L+=lo//i
        H+=up(hi,i)
        lo=lo*l2//D
        hi=up(hi*h2,D)
    return I(2*L,2*H+1)
LOG2=log_small(2,1)

@lru_cache(512)
def log_end(x):
    assert x>0
    n,d,k=x,D,0
    while n<d:
        n*=2
        k-=1
    while n>=2*d:
        d*=2
        k+=1
    return log_small(n,d)+k*LOG2

# For 0 <= t <= 1/4 the positive exponential tail from j=31 is
# at most 2/(31! 4^31). Negative inputs are handled by reciprocation.
from math import factorial
assert 2*D < factorial(31)*4**31
def exp_end(x):
    if x<0:
        return exp_end(-x).inv()
    k=0
    while 4*x>D*(1<<k):
        k+=1
    L=H=lo=hi=D
    for j in range(1,31):
        d=j*D*(1<<k)
        lo=lo*x//d
        hi=up(hi*x,d)
        L+=lo
        H+=hi
    a=I(L,H+1)
    for _ in range(k):
        a=a*a
    return a

