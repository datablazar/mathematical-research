"""Check the comparison of Corollary 5.2 and Theorem 1.3 at the sign change."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def check(d,p,h,sign):
    m = d*p + sign*h
    q,r = divmod(2*m,d)
    assert d%2 == 1 and d>=5 and 0<2*h<d and q>=2 and r
    k = p+sign
    c = F(d*d,2)
    elementary = F(1,4*(q+1)**2*(q+2)**2)
    large = F(h,(2*p+1)**2) * (1/(k+c) - F(1,p+k+1))
    ratio = large / elementary
    assert ratio == 4*h*(p+1-c)*(p+k+1)/(k+c)
    assert ratio <= 0 if p+1 <= c else ratio > 2
    return d+m,ratio


if __name__ == "__main__":
    total = 0
    for d in range(5,32,2):
        first = (d*d-1)//2
        for p in [2,first-1,first,first+1]:
            for h in range(1,(d+1)//2):
                for sign in [-1,1]:
                    n,ratio = check(d,p,h,sign)
                    total += 1
                    if d == 5 and p in (11,12):
                        print("d",d,"p",p,"row budget",n,"ratio",ratio)
    print(total,"exact comparisons")
