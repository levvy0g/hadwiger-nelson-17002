"""Exact signed seam bound from Section 5."""
from fractions import Fraction as Q
from math import comb

# Power basis on [0,1], ascending coefficients. All inputs are rational.
N = 9
RHO = 17100
half = Q(1,2)


def add(*terms):
    out = [Q(0)]*max(len(p) for p in terms)
    for p in terms:
        for i,c in enumerate(p):
            out[i] += c
    return out


def scale(x,p):
    return [x*c for c in p]


def mul(p,q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j] += x*y
    return out


def cap(x,primitive=False):
    # For |x|<=0.55 truncate sqrt(1-x²) above to integrate a diameter
    # term. For a separation term subtract a geometric tail bound.
    assert max(abs(x[0]),abs(sum(x))) <= Q(11,20)
    xx = mul(x,x)
    power = x if primitive else [Q(1)]
    total = power
    c = Q(1)
    for i in range(1,N+2):
        c *= Q(2*i-3,2*i)
        power = mul(power,xx)
        if i <= N:
            total = add(total,scale(c/(2*i+1) if primitive else c,power))
        elif not primitive:
            total = add(total,scale(c*Q(3,2),power))
    return total


def integral(x,length):
    return scale(half,add(cap(x,True),scale(-1,cap(add(x,scale(-2,length)),True))))


def proof(left,right,h,lam):
    # d,a,b,m are affine in the interpolation parameter.
    d,a,b,m = ([u,v-u] for u,v in zip(left,right))
    l = add(a,b,[-lam])
    n = add(scale(half,d),a,scale(-1,m))
    p = add(a,l)
    t = add([(h+lam)/2],d,scale(-1,m))
    for q in (a,b,l,add(m,scale(-1,b)),add(n,scale(-1,a)),
              add([2*h],scale(-1,d),scale(-2,p))):
        assert min(q[0],sum(q)) >= 0
    if any(l):
        for q in (add(t,scale(-1,n)),add([h],scale(-1,m),scale(-1,t),scale(-1,l))):
            assert min(q[0],sum(q)) >= 0
    # Lower polynomial for loss per tile minus lam * H.
    poly = add(
        mul(add(n,scale(-1,a)),cap(add([h-lam],scale(2,a),scale(-half,d),m))),
        mul(add(m,scale(-1,b)),cap(add([2*h],scale(-1,d),m,scale(-1,b)))),
        mul(scale(2,l),cap(add([(3*h-lam)/2],m,a))),
        scale(-1,integral([2*h],a)),scale(-1,integral([2*h],m)),
        scale(-1,integral(add([h+lam],scale(-2,m)),add(n,b))))
    degree = len(poly)-1
    coefficients = [sum(poly[j]*Q(comb(k,j),comb(degree,j)) for j in range(k+1))
                    for k in range(degree+1)]
    assert min(coefficients)>0, (left,right,float(min(coefficients)))
    return min(coefficients)


if __name__=='__main__':
    if not __debug__:
        raise ValueError('Run without -O')
    for h in (Q(1,4),Q(250000000001,10**12)):
        lam = h/RHO
        rows = [(0,6000,0,0),(10000,2000,5000,5000),(14000,1700,4460,4460),
                (18000,1784,2686,4668),(21000,1917,1135,5010),(22000,1962,617,5125),
                (23000,2007,98,5242),(24000,1874,0,5503),(27000,1350,0,6390),
                (35000,lam*10**6,0,8750),(h*10**6,lam*10**6,0,62500)]
        knots = [[Q(v,10**6) for v in row] for row in rows]
        assert knots[0][0]==0 and knots[-1][0]==h
        margin = min(proof(a,b,h,lam) for a,b in zip(knots,knots[1:]))
        print('PASS for h =',h,'loss per tile >= H times',lam,
              '+',int(margin*10**12),'/ 10^12')
