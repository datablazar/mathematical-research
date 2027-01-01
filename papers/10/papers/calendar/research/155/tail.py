"""Enclose two-frequency tail integrals with python-flint 0.9.0 (Arb)."""
from flint import arb, ctx
from peaks import brackets, LEFT, RIGHT

ctx.prec = 100
t = arb(21)/50


def integral(c,d,n):
    # h=r_large/r_small. h>=25/16 has h^2*t>1, no contribution.
    # Reflect both vectors in each principal axis so the first is in quadrant I.
    dirs = [(arb(2*k+1,1)/n).sin_cos_pi() for k in range(n)]
    a,b = 1/(1-c*c),1/(1-d*d)
    det = (a*b).sqrt()
    lo,hi = arb(0),arb(0)

    def f(q):
        if t*q >= 1:
            return arb(0)
        return (1-t*q)**13*(1+13*t*q)/(q*q)

    for k in range(9*n//16):
        left,right = 1+arb(k)/n,1+arb(k+1)/n
        h = left.union(right)
        second = [(h*x,h*y) for y,x in dirs]
        for sy,cx in dirs[:n//4]:
            x,y = c*cx,d*sy
            for u,v in second:
                q = 1+(u-x)**2*a+(v-y)**2*b
                low = max(left*left,q.lower())
                if t*low >= 1:
                    continue
                hi += right*f(low)
                lo += left*f(q.upper())
    scale = 16*det/n**3
    return lo*scale,hi*scale


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    marginal = 2*(1-t)**14
    results = []
    for dates,i,j in [(LEFT,625939,2937),(RIGHT,823448,21677)]:
        brackets(dates,j,i)
        c,d = [arb(2*x+1,1)/2000000 for x in (i,j)]
        low,high = integral(c,d,256)
        print("intersection", low,high)
        results.append((low,high))
    print("difference",results[1][0]-results[0][1],results[1][1]-results[0][0])
    assert 25**2*t>16**2 and marginal < arb(1)/1000
    for (lo,hi),l,r in zip(results,(27,177),(43,264)):
        assert l<lo*10**7 and hi*10**7<r
    assert (results[1][0]-results[0][1])*10**6 > 13
    assert (results[1][1]-results[0][0])*10**6 < 24
    # Orthogonal coordinates give simultaneous probability (1-2t)^14.
    l,r = integral(arb(0),arb(0),32)
    assert l < (1-2*t)**14 < r
    print("Tail enclosures and orthogonal control passed")
