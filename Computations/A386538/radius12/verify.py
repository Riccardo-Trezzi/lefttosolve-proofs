"""Independent exact certificate for a simplified A386538 counterexample.

No third-party packages. Radius 12 and center (3/10,0) give area 425,
where every disk of radius 12 centered in Z^2 has maximum area 424.
The earlier radius-7 witness already existed locally before this run.
"""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
BASE = [(-12,0),(-11,-4),(-10,-6),(-6,-10),(-4,-11),(0,-12),
        (4,-11),(6,-10),(10,-6),(11,-4),(12,0),(11,4),(10,6),
        (6,10),(4,11),(0,12),(-4,11),(-6,10),(-10,6),(-11,4)]
WITNESS = [(-11,-4),(-10,-6),(-6,-10),(-4,-11),(5,-11),(8,-9),
           (10,-7),(11,-5),(12,-2),(12,2),(11,5),(10,7),(8,9),
           (5,11),(-4,11),(-6,10),(-10,6),(-11,4)]

def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def area2(poly):
    return sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]))

def inside(poly, p):
    return all(cross(a,b,p)>=0 for a,b in zip(poly,poly[1:]+poly[:1]))

def disk_points(a, d):
    # Both centers tested lie in [0,1]. Radius is 12, so the box is exhaustive.
    return [(x,y) for x in range(-12,14) for y in range(-12,13)
            if (d*x-a)**2+(d*y)**2 <= (12*d)**2]

def strict_convexity(poly):
    return all(cross(poly[i-1],poly[i],poly[(i+1)%len(poly)])>0
               for i in range(len(poly)))

def radical_nonpositive(a,b,d):
    # Exact decision whether a+b*sqrt(d)<=0, with integer d>0.
    if b==0:
        return a<=0
    if b>0:
        return a<=0 and b*b*d<=a*a
    return a<=0 or a*a<=b*b*d

def at_algebraic_center(vertex,a,b,d):
    # Squared distance minus 144 at center (a+b*sqrt(d),0).
    x,y=vertex
    return radical_nonpositive((x-a)**2+b*b*d+y*y-144,-2*(x-a)*b,d)

def main():
    base_points=disk_points(0,1)
    assert len(base_points)==441
    assert area2(BASE)==848
    assert strict_convexity(BASE)
    assert all(p in base_points for p in BASE)
    assert all(inside(BASE,p) for p in base_points)
    assert all(abs(x)+abs(y)<=16 and 2*abs(x)+abs(y)<=26
               and abs(x)+2*abs(y)<=26 and 4*abs(x)+abs(y)<=48
               and abs(x)+4*abs(y)<=48 for x,y in base_points)
    assert area2(WITNESS)==850
    assert strict_convexity(WITNESS)
    assert all(at_algebraic_center(p,10,-1,95) for p in WITNESS)
    assert all(at_algebraic_center(p,-11,8,2) for p in WITNESS)
    witnesses=[]
    for a,d in [(3,10),(2,7)]:
        points=disk_points(a,d)
        assert len(points)==452
        assert all(p in points for p in WITNESS)
        assert all(inside(WITNESS,p) for p in points)
        distances=[(d*x-a)**2+(d*y)**2 for x,y in WITNESS]
        assert max(distances)<144*d*d
        witnesses.append(dict(center=[f'{a}/{d}','0'],vertices=WITNESS,
                              twice_area=850,area=425,point_count=len(points),
                              distance_numerators=distances,
                              distance_denominator=d*d,
                              max_distance_numerator=max(distances),
                              squared_radius=144))
    report=dict(problem='oeis-a386538',radius=12,
                integer_center_vertices=BASE,integer_center_area=424,
                integer_center_twice_area=848,integer_center_points=441,
                witnesses=witnesses,exact_arithmetic=True,
                fixed_witness_center_interval=['10-sqrt(95)','8*sqrt(2)-11'],
                lean_certification=False,publication=False,
                provenance='Simpler witness discovered in this run; radius-7 witness already existed locally.')
    (ROOT/'certificate.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))

if __name__=='__main__':
    main()
