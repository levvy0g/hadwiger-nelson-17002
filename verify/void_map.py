"""Integer witnesses for the obstructed fraction of deleted area."""
import json
from fractions import Fraction
from itertools import product
from pathlib import Path

S = 10**12
SOURCE = Path(__file__).resolve().parents[1]/"data/coloring.json"


def tick(v):
    a = Fraction(v)*S
    assert a.denominator == 1
    return int(a)


def outline(pieces):
    edges = set()
    for poly in pieces:
        for a,b in zip(poly,poly[1:]+poly[:1]):
            if (b,a) in edges:
                edges.remove((b,a))
            else:
                edges.add((a,b))
    follow = dict(edges)
    v = min(follow)
    p = []
    while v in follow:
        p.append(v)
        v = follow.pop(v)
    assert len(p) == len(edges) and v == p[0]
    return p


def translated(a, b, U, V):
    # The x and y intervals must both be at distance at most one.
    bounds = []
    for x,y,w in zip(zip(*a),zip(*b),(U,V)):
        bounds.append(range(-((max(y)-min(x)+S)//w), (max(x)-min(y)+S)//w+1))
    for i,j in product(*bounds):
        yield [(x+i*U,y+j*V) for x,y in b]


def witnesses(P,Q,D):
    # The far point separates the slab from its unit disk via a
    # supporting half-plane. Use an exact squared dot product.
    n = len(P)
    x,y = sum(a for a,b in P),sum(b for a,b in P)
    u,v = max(Q,key=lambda p:(x-n*p[0])**2+(y-n*p[1])**2)
    a,b = x-n*u,y-n*v
    proj = min(a*(r-u)+b*(s-v) for r,s in P)
    if proj<=0 or proj**2<=D*D*(a*a+b*b):
        return False
    # A fixed near point within the unit disk of every corner suffices.
    for j,(u,v) in enumerate(Q):
        dx,dy = Q[j-1][0]-u,Q[j-1][1]-v
        if (x-n*u)**2+(y-n*v)**2<(n*D)**2 and all((r-u)**2+(s-v)**2<D*D for r,s in P):
            return True
        m = n*(dx*dx+dy*dy)
        t = dx*(x-n*u)+dy*(y-n*v)
        if 0<t<m and all(((r-u)*m-t*dx)**2+((s-v)*m-t*dy)**2<(D*m)**2 for r,s in P):
            return True
    return False


def blocked(gap,instances,N=300,depth=5):
    a,b = sorted(set(x for x,y in gap))
    p,q = (sorted(y for x,y in gap if x==t) for t in (a,b))
    n = 2**depth
    groups = [[[(u*n*N,v*n*N) for u,v in Q] for Q in group] for group in instances]

    def test(i,j):
        # Integer coordinates with denominator n*N. Discard 1/N of
        # the gap height above and below at every abscissa.
        P = []
        for k in (i,j):
            low = p[0]*(n-k)+q[0]*k
            high = p[-1]*(n-k)+q[-1]*k
            x = (a*(n-k)+b*k)*N
            P.extend([(x,low*(N-1)+high),(x,high*(N-1)+low)])
        if all(any(witnesses(P,Q,S*n*N) for Q in group) for group in groups):
            return (b-a)*(j-i)*(N-2)*((p[-1]-p[0])*(2*n-i-j)+(q[-1]-q[0])*(i+j))
        if j-i>1:
            k = (i+j)//2
            return test(i,k)+test(k,j)
        return 0

    # Twice the area in square ticks.
    return Fraction(test(0,n),N*n*n)


def read_period():
    data = json.loads(SOURCE.read_text())
    U,V = tick(data['lattice'][0][0]),tick(data['lattice'][1][1])
    cells = []
    for cell in data['cells']:
        pieces = [[(tick(x),tick(y)) for x,y in part['polygon']] for part in cell['pieces']]
        if cell['color']:
            cells.append((cell['color'],outline(pieces)))
        else:
            gaps = pieces
    return U,V,cells,gaps
