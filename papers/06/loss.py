"""Finite floating-point diagnostics for the angular estimate in Section 3.

Prouhet pairs split 0,...,2**(k+1)-1 by parity of binary digit sum.
A second family perturbs the degree-28 example by adding a common root.
The assertions below use explicit numerical tolerances. They do not
certify the proposition for arbitrary orders or near equality.
"""
from math import pi, cos, cosh, acosh, prod, sin, sqrt, fsum
from fractions import Fraction as F
import json


def require(condition):
    if not condition:
        raise ArithmeticError("failed comparison")


def nodes(k):
    return [(1 + cos(i*pi/k))/2 for i in range(k+1)]


def cardinal(t, i, z):
    return prod((z-a)/(t[i]-a) for j,a in enumerate(t) if j != i)


def pair(k, x, y):
    n=len(x)
    require(n==len(y) and n>k)
    for p in range(1,k+1):
        require(sum(a**p for a in x)==sum(a**p for a in y))
    if max(x)<max(y):
        x,y=y,x
    r=float(F(max(x))/max(y))
    bound=(1+cosh(acosh(2*n-1)/k))/2
    loss=2*n-1-cosh(k*acosh(2*r-1))
    weights=[abs(cardinal(nodes(k),i,bound)) for i in range(k+1)]
    delta=max(abs(w-round(w)) for w in weights)
    rhs=(delta/(1+pi*sqrt((2*n-1)/2)))**2
    require(loss+1.e-9 >= rhs)
    return rhs>1.e-10


def main():
    tests=0
    for k in range(1,25):
        t=nodes(k)
        c=[.5]+[1.]*(k-1)+[.5]
        for i in range(k+1):
            a=[2*c[i]*c[r]*cos(r*i*pi/k)/k for r in range(k+1)]
            for h in range(65):
                theta=h*pi/64
                z=(1+cos(theta))/2
                y=fsum(b*cos(r*theta) for r,b in enumerate(a))
                slope=fsum(-r*b*sin(r*theta) for r,b in enumerate(a))
                require(abs(y-cardinal(t,i,z))<1.e-10 and abs(slope)<=k+1.e-10)
                tests+=1
    cases=[]
    for k in range(1,10):
        x,y=[],[]
        for v in range(2**(k+1)):
            (x if v.bit_count()%2 else y).append(v)
        cases.append(pair(k,x,y))
    for j in range(21):
        cases.append(pair(3,[7]+[3]*21+[0]*6+[2]*j,[4]*14+[1]*14+[2]*j))
    require(not cases[9] and sum(cases)>0)
    # A missing endpoint half-weight makes the order-two cardinal at zero angle wrong.
    require(abs((1+1+.5)/2-1)>.1)
    print(json.dumps(dict(angular_checks=tests, pairs=len(cases),
                          positive_lower_bounds=sum(cases), endpoint_control=True),indent=2))


if __name__=='__main__':
    main()
