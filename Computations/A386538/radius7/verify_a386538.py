"""Exact A386538 counterexample certificate, using only the standard library."""
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RADIUS = 7
ORIGIN_HULL = [(-7, 0), (-6, -3), (-3, -6), (0, -7), (3, -6),
               (6, -3), (7, 0), (6, 3), (3, 6), (0, 7), (-3, 6), (-6, 3)]
WITNESS = [(-6, -3), (-3, -6), (3, -6), (5, -5), (7, -1),
           (7, 1), (6, 4), (4, 6), (1, 7), (-1, 7), (-3, 6), (-6, 3)]


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def area_twice(p):
    return sum(x*v - y*u for (x, y), (u, v) in zip(p, p[1:] + p[:1]))


def in_polygon(p, hull):
    return all(cross(a, b, p) >= 0 for a, b in zip(hull, hull[1:] + hull[:1]))


def points_in_disc(center_scaled, scale):
    # A deliberately larger bounding square, independently checked below.
    cx, cy = center_scaled
    assert -10 < Fraction(cx, scale)-RADIUS
    assert Fraction(cx, scale)+RADIUS < 10
    assert -10 < Fraction(cy, scale)-RADIUS
    assert Fraction(cy, scale)+RADIUS < 10
    return [(x, y) for x in range(-10, 11) for y in range(-10, 11)
            if (scale*x-cx)**2 + (scale*y-cy)**2 <= (scale*RADIUS)**2]


def verify():
    integer_points = points_in_disc((0, 0), 1)
    shifted_points = points_in_disc((2, 1), 8)
    assert len(integer_points) == 149
    assert len(shifted_points) == 155
    for hull, points in [(ORIGIN_HULL, integer_points), (WITNESS, shifted_points)]:
        assert all(p in points for p in hull)
        assert all(in_polygon(p, hull) for p in points)
        assert all(cross(hull[i-1], hull[i], hull[(i+1) % len(hull)]) > 0
                   for i in range(len(hull)))
    # Every eligible polygon lies in this convex hull, which is itself eligible.
    assert area_twice(ORIGIN_HULL) == 276
    assert area_twice(WITNESS) == 278
    assert all(abs(x)+abs(y) <= 9 and 3*abs(x)+abs(y) <= 21
               and abs(x)+3*abs(y) <= 21 for x, y in integer_points)
    distances_scaled = [(8*x-2)**2 + (8*y-1)**2 for x, y in WITNESS]
    assert max(distances_scaled) == 3125 < 3136
    cert = {
        'problem': 'https://lefttosolve.com/p/oeis-a386538',
        'source': 'https://oeis.org/A386538',
        'radius': 7,
        'center': ['1/4', '1/8'],
        'vertices': WITNESS,
        'area': '139',
        'integer_center_maximum_area': '138',
        'integer_center_hull': ORIGIN_HULL,
        'integer_center_lattice_point_count': len(integer_points),
        'shifted_center_lattice_point_count': len(shifted_points),
        'vertex_squared_distances_numerators_over_64': distances_scaled,
        'maximum_squared_distance': '3125/64',
        'squared_radius': 49,
        'all_points_enclosed': True,
        'strict_convexity': True,
        'counterexample_verified': True,
        'claim': 'The unconstrained-center optimum is at least 139, exceeding 138.',
        'novelty': 'No earlier refutation found in checked sources; priority is not certified.',
        'lean_checked': False,
        'published': False,
    }
    (ROOT/'a386538_verification.json').write_text(json.dumps(cert, indent=2)+'\n', encoding='utf-8')
    make_svg(integer_points, shifted_points)
    return cert


def make_svg(integer_points, shifted_points):
    width, height, scale = 1240, 690, 31
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}">',
             '<rect width="1240" height="690" fill="#fafafa"/>',
             '<g font-family="Arial, sans-serif" fill="#152635">',
             '<text x="42" y="40" font-size="25" font-weight="bold">Un controesempio alla congettura A386538</text>',
             '<text x="42" y="69" font-size="17">Stesso raggio 7, vertici interi, area maggiore spostando il centro</text>']
    for center_x, center_y, hull, pts, ox, title, subtitle in [
        (0, 0, ORIGIN_HULL, integer_points, 315, 'Centro (0, 0)', 'Area massima 138'),
        (.25, .125, WITNESS, shifted_points, 925, 'Centro (1/4, 1/8)', 'Area del poligono 139')]:
        oy = 372
        def xy(x, y):
            return ox+scale*x, oy-scale*y
        parts += [f'<text x="{ox}" y="107" text-anchor="middle" font-size="21" font-weight="bold">{title}</text>',
                  f'<text x="{ox}" y="133" text-anchor="middle" font-size="18">{subtitle}</text>']
        for n in range(-7, 8):
            x, _ = xy(n, 0)
            _, y = xy(0, n)
            parts.append(f'<path d="M{x},{oy-7.3*scale} V{oy+7.3*scale} M{ox-7.3*scale},{y} H{ox+7.3*scale}" stroke="#e5e9ed" stroke-width="1"/>')
        cx, cy = xy(center_x, center_y)
        parts.append(f'<circle cx="{cx}" cy="{cy}" r="{7*scale}" fill="none" stroke="#263746" stroke-width="2"/>')
        vertices = ' '.join(f'{xy(x,y)[0]},{xy(x,y)[1]}' for x,y in hull)
        parts.append(f'<polygon points="{vertices}" fill="#16998e" fill-opacity="0.19" stroke="#087f75" stroke-width="2.5"/>')
        for x, y in pts:
            px, py = xy(x,y)
            parts.append(f'<circle cx="{px}" cy="{py}" r="1.6" fill="#73808b"/>')
        for x, y in hull:
            px, py = xy(x,y)
            parts.append(f'<circle cx="{px}" cy="{py}" r="3.5" fill="#087f75"/>')
        parts.append(f'<circle cx="{cx}" cy="{cy}" r="4" fill="#b85020"/>')
    parts += ['<text x="620" y="637" text-anchor="middle" font-size="17">Verifica esatta di tutti i vertici    distanza al quadrato ≤ 3125/64 &lt; 49</text>',
              '<text x="620" y="665" text-anchor="middle" font-size="14" fill="#566573">Fonte della congettura OEIS A386538    Calcoli e certificato riproducibili allegati</text>',
              '</g></svg>']
    (ROOT/'controesempio_a386538.svg').write_text('\n'.join(parts), encoding='utf-8')


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
