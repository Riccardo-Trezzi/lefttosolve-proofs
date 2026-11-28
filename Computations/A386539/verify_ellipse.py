"""Exact, standard-library certificate for the A386539 counterexample."""
from fractions import Fraction
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
CENTERED = [(-4,0),(-2,-2),(0,-3),(2,-2),(4,0),(2,2),(0,3),(-2,2)]
SHIFTED = [(-3,-1),(-2,-2),(3,-2),(4,-1),(4,1),(2,3),(-1,3),(-3,1)]

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def area(poly):
    return Fraction(sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])),2)

def in_convex(poly, point):
    return all(cross(a,b,point)>=0 for a,b in zip(poly,poly[1:]+poly[:1]))

def verify():
    # The ellipse itself implies |x|<=4 and |y|<=3, so this is exhaustive.
    points=[(x,y) for x in range(-4,5) for y in range(-3,4) if 9*x*x+16*y*y<=144]
    assert len(points)==35
    assert all(9*x*x+16*y*y<=144 for x,y in CENTERED)
    assert all(in_convex(CENTERED,p) for p in points)
    assert all(cross(CENTERED[i-1],CENTERED[i],CENTERED[(i+1)%8])>0 for i in range(8))
    assert area(CENTERED)==28
    lhs=[9*(2*x-1)**2+4*(4*y-1)**2 for x,y in SHIFTED]
    assert all(v<=576 for v in lhs)
    assert all(cross(SHIFTED[i-1],SHIFTED[i],SHIFTED[(i+1)%8])>0 for i in range(8))
    assert area(SHIFTED)==30
    report=dict(semiaxes=[4,3],center=['1/2','1/4'],centered_lattice_count=len(points),
                centered_points=points,centered_hull=CENTERED,centered_maximum=28,
                shifted_polygon=SHIFTED,shifted_area=30,
                exact_membership_lhs=lhs,exact_membership_rhs=576,
                conclusion='30 > 28, hence the center-independence conjecture is false')
    (ROOT/'A386539_exact_certificate.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    return points

if __name__=='__main__': verify()
