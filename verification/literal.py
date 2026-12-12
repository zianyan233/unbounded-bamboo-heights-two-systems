"""Explicit point, incidence, normalization, and periodic-cut verification.

The ground set here consists of tuples written from the bottom to the
root. All calculations are exact. No optimization package is needed.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def build(d, k):
    shape = []
    for _ in range(k):
        shape.append(d*prod(shape)+2)
    points = list(product(*(range(b) for b in shape)))
    n = len(points)
    assert 2**(2**k-1) <= n <= (d+2)**(2**k-1)
    # For every suffix above coordinate i, record its child point blocks.
    levels = {}
    equal = [dict.fromkeys(range(b), 0) for b in shape]
    for t, x in enumerate(points):
        for i, q in enumerate(x):
            equal[i][q] |= 1 << t
            tag = (i, x[i+1:])
            if tag not in levels:
                levels[tag] = [0]*shape[i]
            levels[tag][q] |= 1 << t
    full = (1 << n)-1
    groups = list(levels.values())

    def legal(mask):
        for siblings in groups:
            if all(mask & child for child in siblings):
                return False
        return True

    # Binary matrix rows: differ from the indexing point in every position.
    rows = []
    for x in points:
        row = full
        for i, q in enumerate(x):
            row &= ~equal[i][q]
        assert legal(row)
        rows.append(row.to_bytes((n+7)//8, "little"))
    sizes = {sum(b.bit_count() for b in line) for line in rows}
    assert len(sizes) == 1
    width, = sizes
    assert width == prod(b-1 for b in shape)
    assert d*n+1 == (d+1)**(2**k)
    assert width == (d+1)**(2**k - 1)
    r = Q(d-1, d)
    weight = r / width
    extra = 1 - n*weight
    assert extra >= 0 and legal(0) and n*weight+extra == 1
    for t in range(n):
        j, u = divmod(t, 8)
        count = sum((line[j] >> u) & 1 for line in rows)
        assert count*weight == r

    # Color each point in the bottom-up construction. At step i, move
    # the one color equal to the copy index into the new class.
    colors = [0]*(k+1)
    for t, x in enumerate(points):
        c = 0
        for i, q in enumerate(x):
            if c == q:
                c = i+1
        colors[c] |= 1 << t
    assert sum(colors) == full and all(legal(line) for line in colors)
    assert all(colors)
    assert all(not (a & b) for a, b in combinations(colors, 2))

    # Visit every point in every cut over two periods, including the wrap.
    state = [0]*n
    pre = post = 0
    for _ in range(2):
        for cut in colors:
            state = [z+1 for z in state]
            pre = max(pre, max(state))
            state = [0 if (cut>>i)&1 else z for i,z in enumerate(state)]
            post = max(post, max(state))
        assert set(state) == set(range(k+1))
    assert pre*r == (k+1)*r and post*r == k*r
    print(f"D={d} k={k} n={n} matrix={n*n} width={width} rate={r} "
          f"atom={weight} extra_empty={extra} pre={pre*r} post={post*r}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for d, last in ((2, 3), (3, 2), (7, 2), (100, 1)):
        for k in range(last+1):
            build(d, k)
    print("PASS: all listed cut matrices and schedules, both height conventions.")
