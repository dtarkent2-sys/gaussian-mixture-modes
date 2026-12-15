"""Exact rational checks for the numerical inequalities in paper.tex (Python 3.9+).

These computations complement the analytical arguments. They do not run Lean
or establish the extension lemma. Run with python3 checks/verify.py.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Use Python without -O so assertions are checked.")


def exp_bounds(x):
    """Enclose exp(x) for 0 <= x <= 17 by bounding the tail geometrically."""
    assert 0 <= x <= 17
    term = total = Q(1)
    for j in range(1, 77):
        term *= x / j
        total += term
    return total, total + term * x / 77 / (1 - x / 78)


def g(t):
    lo, hi = exp_bounds(Q(t)**2 / 2)
    return 1/hi, 1/lo


def scale(a, interval):
    x, y = interval
    return (a*x, a*y) if a >= 0 else (a*y, a*x)


def q(t):
    return scale(Q(t), g(t))


def psi(t):
    return scale(Q(t)**2-1, g(t))


def lattice():
    b, e, D = Q('0.18'), Q('0.17'), Q('4.4')
    A = (1-b*b)*(1-b*b/2)
    assert (A-Q('.94')-Q(2,799))/2 > Q(1,250)
    assert e*(1-b*b/2) > Q(1,6) > Q('.153')+Q(10,8789)
    assert D*D*g(D)[1] < Q(1,800)
    for t, threshold in [(D, 800*D*D), (Q('2.34'), Q('2.34')/Q('.153')),
                         (Q('2.7'), 6*(Q('2.7')**2-1))]:
        term = total = Q(1)
        for j in range(1, 17):
            term *= t*t/(2*j)
            total += term
        assert total > threshold
    assert psi('2.34')[1] < Q('0.3') and psi('2.7')[1] < Q(1,6)
    assert q('2.34')[1] < Q('.153')
    assert Q('0.3')+Q(1,6)+Q(2,799) < Q('.47')
    assert -Q(3,2)*psi('.94')[1]-Q(6,799) > Q('.1')
    assert Q(15,8789) < Q(1,500)
    z = Q(1,800)
    assert 12*z*(1+z)/(1-z)**3 < Q('.016')
    assert 6/D*z/(1-z) < Q('.002')
    for m in range(1, 101):
        A = range(-(m//2), (m+1)//2)
        B = range(-A[-1], 1-A[0])
        triangles = sum(-i-j-h in B for i in A for j in A for h in (0, 1))
        assert triangles == 3*m*m//2
        s = 3*m
        N = 3*m*m + 3*comb(m, 2) + triangles
        for k in range(s, s+3):
            assert N + k == comb(k+1, 2) + triangles
            N += k
    print("Lattice bounds and sample count identities passed (1 <= m <= 100).")


def four():
    # Opposite signs at the two endpoints give an interior root.
    assert q('.14')[0] > q('2.42')[1]
    assert q('.10')[1] < q('2.50')[0]
    for t, bound in [('.91','-.11'), ('.15','-.96'), ('2.41','.27'), ('.01','-.99')]:
        assert psi(t)[1] < Q(bound)
    assert Q('1.732')**2 < 3 < Q('1.734')**2
    assert 10*Q('1.732') - Q('1.35') - Q('.01') > 15
    assert Q('2.7')**112 > 225*10**40
    assert Q('.99')*(1-Q('.867')) > Q('.12')+Q('2e-40')
    assert Q('.06')*Q('.01')**2 > Q('2e-40')*Q('.01')
    print("Four-component example passed the scalar bounds.")


def rounded_data(normals, centre, residuals, eigenvalues):
    """Check the two rounded columns in Table 2 using rational bounds."""
    x, y = centre
    half = Q(1, 2000)
    a11 = a22 = a12 = Q(0)
    error = Q(0)
    assert len(residuals) == 5 and len(eigenvalues) == 2
    for (a, b), approx in zip(normals, residuals):
        r = a*x + b*y - Q(25, 16)
        assert abs(r - approx) < half
        lo, hi = psi(r)
        w = (lo + hi)/2
        a11 += w*a*a
        a12 += w*a*b
        a22 += w*b*b
        # Each normal outer product has operator norm one.
        error += (hi - lo)/2
    mid = (a11 + a22)/2
    rad_sq = ((a11 - a22)/2)**2 + a12*a12
    # Eigenvalues of the midpoint matrix are mid +/- sqrt(rad_sq).
    for distance in (eigenvalues[0] - mid, mid - eigenvalues[1]):
        low = distance - half + error
        high = distance + half - error
        assert 0 <= low < high and low**2 < rad_sq < high**2


def pentagram():
    normals = [(Q(a,c),Q(b,c)) for a,b,c in
               [(2015,1632,2593),(-135,352,377),(-1443,-76,1445),
                (-380,-1419,1469),(665,-432,793)]]
    for i,(a,b) in enumerate(normals):
        assert a*a+b*b == 1
        assert all(a*d != b*c for c,d in normals[:i])
    source = (Path(__file__).resolve().parents[1] / 'paper.tex').read_text()
    rows = re.findall(r'^\\pointrow\{(\d+)\}\{(-?\d+\.\d+)\}\{(-?\d+\.\d+)\}',source,re.M)
    assert [int(i) for i,_,_ in rows] == list(range(15))
    points = [(Q(x),Q(y)) for _,x,y in rows]
    cols = re.findall(r'^\\pointrow(?:\{[^}]*\}){3}\{([^}]+)\}\{([^}]+)\}', source, re.M)
    assert len(cols) == 15
    for centre, (res, eig) in zip(points, cols):
        rounded_data(normals, centre, list(map(Q, res.split(','))), list(map(Q, eig.split(','))))
    radius, c = Q(1,200), Q(1,250)
    for i,(x,y) in enumerate(points):
        assert all((x-u)**2+(y-v)**2 > (2*radius)**2 for u,v in points[:i])
        gx = [Q(0),Q(0)]
        gy = [Q(0),Q(0)]
        xx = yy = c
        xy = Q(0)
        for a,b in normals:
            r = a*x+b*y-Q(25,16)
            for coord, coeff in [(gx,-a),(gy,-b)]:
                lo,hi = scale(coeff,q(r))
                coord[0] += lo
                coord[1] += hi
            # Upper bound each scalar coefficient before multiplying by a
            # positive semidefinite outer product. Round upwards to 12 places.
            l,h = max(0,abs(r)-radius), abs(r)+radius
            assert h*h <= 3 or l*l >= 3
            p = psi(h if h*h <= 3 else l)[1]
            w = Q(-(-p*10**12 // 1),10**12)
            xx += w*a*a
            yy += w*b*b
            xy += w*a*b
        assert xx < 0 and xx*yy > xy*xy, i
        norm_sq = sum(max(abs(l),abs(h))**2 for l,h in [gx,gy])
        assert norm_sq < Q('1.11e-6')**2 < (c*radius/2)**2, i
    print("All 15 pentagram discs passed separation, curvature and boundary checks.")


if __name__ == "__main__":
    lattice()
    four()
    pentagram()
