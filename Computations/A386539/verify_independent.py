import json
from pathlib import Path
from datetime import datetime, timezone

base=Path(__file__).resolve().parent
centered=[(-4,0),(-2,-2),(0,-3),(2,-2),(4,0),(2,2),(0,3),(-2,2)]
shifted=[(-3,-1),(-2,-2),(3,-2),(4,-1),(4,1),(2,3),(-1,3),(-3,1)]
def cross(a,b,p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
def twice_area(v):
    return sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(v,v[1:]+v[:1]))
def convex(v):
    return all(cross(a,b,p)>=0 for a,b in zip(v,v[1:]+v[:1]) for p in v)

assert convex(centered) and convex(shifted)
assert len(set(centered))==len(centered) and len(set(shifted))==len(shifted)
assert twice_area(centered)==56 and twice_area(shifted)==60
points=[(x,y) for x in range(-4,5) for y in range(-3,4) if 9*x*x+16*y*y<=144]
assert all(p in points for p in centered)
assert all(cross(a,b,p)>=0 for a,b in zip(centered,centered[1:]+centered[:1]) for p in points)
shift_values=[9*(4*x-2)**2+16*(4*y-1)**2 for x,y in shifted]
assert max(shift_values)<=2304
rows={str(x):[y for y in range(-3,4) if (x,y) in points] for x in range(-4,5)}
record={
 'verified_at_utc':datetime.now(timezone.utc).isoformat(),
 'problem':'oeis-a386539',
 'semiaxes':[4,3],
 'shifted_center':['1/2','1/4'],
 'integer_scaled_ellipse_bound':2304,
 'vertex_ellipse_values':shift_values,
 'shifted_vertices':shifted,
 'shifted_twice_area':60,
 'centered_vertices':centered,
 'centered_twice_area':56,
 'centered_all_lattice_points':points,
 'centered_rows':rows,
 'centered_hull_contains_all_lattice_points':True,
 'each_polygon_convex':True,
 'conclusion':'A feasible polygon at a fractional center has area 30, larger than the maximum 28 for any integer center.',
 'prior_status':'Open PR 45789, posted before this calculation, refutes the same conjecture with equal semiaxes 7,7 and area 139 versus 138. This certificate is an independently computed unequal-axis witness and makes no first-disproof claim.'
}
(base/'A386539_verified.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:record[k] for k in ['semiaxes','shifted_center','vertex_ellipse_values','shifted_twice_area','centered_twice_area','centered_hull_contains_all_lattice_points','each_polygon_convex']},indent=2))
