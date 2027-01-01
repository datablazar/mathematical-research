"""Numerical cross-check in arbitrary bases. Requires NumPy."""
import numpy as np
from peaks import LEFT, RIGHT


def estimate(times, n, m, phase):
    cols = []
    for period in (12,4):
        angle = phase+2*np.pi*np.array(times)/period
        raw = np.column_stack((np.sin(angle),np.cos(angle)))
        cols.append(np.linalg.qr(raw-raw.mean(axis=0))[0])
        phase *= -1
    # Whiten all four coordinates together. No principal cosines as inputs.
    axes = np.hstack(cols)
    factor = np.linalg.cholesky(axes.T @ axes)
    # Gauss-Legendre on squared radius, uniform angle.
    r,weights = np.polynomial.legendre.leggauss(n)
    z = (np.sqrt(.04*(r[:,None]+1))*np.exp(2j*np.pi*np.arange(m)/m)).ravel()
    x,y = np.meshgrid(z,z)
    u = np.array([x.real,x.imag,y.real,y.imag]).reshape(4,-1)
    w = np.repeat(weights/(2*m),m)
    rem = 1-(np.linalg.solve(factor,u)**2).sum(axis=0)
    assert rem.min()>0
    mass = (rem**12) @ np.outer(w,w).ravel()
    return 1-182*.08**2*mass/np.prod(np.diag(factor))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for dates,lo,hi in [(LEFT,.50593585,.50593596),(RIGHT,.48252490,.48252506)]:
        a,b = estimate(dates,7,25,0), estimate(dates,9,32,.37)
        assert lo < a < hi and abs(a-b)<1e-12
        print("direct cubature",format(a,'.12f'),format(b,'.12f'))


def annuli(times, n, m):
    # Integrate both squared radii directly above .42, truncating outside support.
    cols = []
    for period in (12,4):
        angle = 2*np.pi*np.array(times)/period
        raw = np.column_stack((np.sin(angle),np.cos(angle)))
        cols.append(np.linalg.qr(raw-raw.mean(axis=0))[0])
    axes = np.hstack(cols)
    gram = axes.T @ axes
    inv = np.linalg.inv(gram)
    r,w = np.polynomial.legendre.leggauss(n)
    z = (np.sqrt(.71+.29*r[:,None])*np.exp(2j*np.pi*np.arange(m)/m)).ravel()
    nodes = np.array([z.real,z.imag])
    weights = np.repeat(.29*w/m,m)
    mass = 0
    for (x,y),weight in zip(nodes.T,weights):
        coords = np.vstack((np.full_like(nodes[0],x),np.full_like(nodes[1],y),nodes))
        rem = 1-(coords*(inv @ coords)).sum(axis=0)
        mass += weight*(np.maximum(rem,0)**12 @ weights)
    return 182*mass/np.sqrt(np.linalg.det(gram))


if __name__ == "__main__":
    for dates,l,r in [(LEFT,27,43),(RIGHT,177,264)]:
        a,b = annuli(dates,22,64),annuli(dates,30,96)
        assert l < b*1e7 < r and abs(a-b)<1e-9
        print("direct annuli",format(a,'.12f'),format(b,'.12f'))
