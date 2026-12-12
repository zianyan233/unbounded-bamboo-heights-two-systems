"""Exhaustive orbit-free counters for finite test instances.

The first automaton classifies all 3**n pairs (restriction, subset). The
second counts all covers among all 2**(m*n) ordered m-tuples of subsets.
Neither needs the proposed bounds to construct its transition tables.
"""
from collections import Counter
from hashlib import sha256
from itertools import product


def record(table, state, data):
    """A disjoint union: count all inputs, keep min slack and max size."""
    if state in table:
        n, lo, hi = table[state]
        data = n + data[0], min(lo, data[1]), max(hi, data[2])
    table[state] = data


def combine(x, y):
    return x[0]*y[0], x[1]+y[1], x[2]+y[2]


def leaf(d):
    # State: is the subset nonempty, legal, extendible in the restriction?
    # Data: count, min (d+1)|J|-d|S|, max |J|.
    return {(False, True, False): (1, 0, 0),   # S=J=empty
            (False, True, True): (1, -d, 0),   # S=point, J=empty
            (True, True, False): (1, 1, 1)}    # S=J=point


def restriction_step(child, b):
    # Keep whether any child is occupied, the number of empty children
    # truncated at two, legality so far, whether one can extend inside
    # an occupied child, and whether one can start an empty child.
    m = {(False, 0, True, False, False): (1, 0, 0)}
    for _ in range(b):
        nxt = {}
        for (any_used, holes, good, inside, outside), data in m.items():
            for (used, legal, add), row in child.items():
                state = (any_used or used, min(2, holes+int(not used)),
                         good and legal, inside or (used and add),
                         outside or (not used and add))
                record(nxt, state, combine(data, row))
        m = nxt
    out = {}
    for (used, holes, good, inside, outside), data in m.items():
        good = good and holes > 0
        add = good and (inside or (holes == 2 and outside))
        record(out, (used, good, add), data)
    return out


def all_covers(shape, m):
    """Keep the exact support of the tuple: the colors actually used."""
    full = (1 << m)-1
    table = Counter({i: 1 for i in range(1, full+1)})
    for b in shape:
        # A parent color must not occur in the intersection of the
        # child supports. It occurs globally iff it occurs in their union.
        progress = Counter({(0, full): 1})
        for _ in range(b):
            nxt = Counter()
            for (a, z), u in progress.items():
                for j, v in table.items():
                    nxt[(a | j, z & j)] += u*v
            progress = nxt
        table = Counter({a: v for (a, z), v in progress.items() if z == 0})
    return sum(table.values())


def raw_star(d, b):
    """No aggregation: compute all statuses at the first branching level."""
    legal = lambda s: len(s) < b
    result = {}
    for word in product(range(3), repeat=b):
        s = {i for i, t in enumerate(word) if t}
        a = {i for i, t in enumerate(word) if t == 2}
        key = bool(a), legal(a), any(legal(a | {x}) for x in s - a)
        record(result, key, (1, (d+1)*len(a)-d*len(s), len(a)))
    assert result == restriction_step(leaf(d), b)
    for m in range(4):
        direct = 0
        for rows in product(range(1 << b), repeat=m):
            if any(x.bit_count() == b for x in rows):
                continue
            bits = 0
            for x in rows:
                bits |= x
            direct += bits == (1 << b)-1
        assert direct == all_covers([b], m)


def token(x):
    """Fingerprint a large nonnegative count without decimal conversion."""
    if x.bit_length() <= 50:
        return str(x)
    return f"{x.bit_length()}bits:" + sha256(x.to_bytes((x.bit_length()+7)//8, 'big')).hexdigest()[:16]


def exhaustive(d, depth):
    tab, n, shape = leaf(d), 1, []
    for j in range(depth+1):
        assert sum(z[0] for z in tab.values()) == 3**n
        assert tab[(False, True, False)] == (1, 0, 0)
        count, slack, rank = tab[(True, True, False)]
        assert slack >= 1
        assert max(x[2] for s, x in tab.items() if s[1]) == rank
        assert d*n+1 <= n+d*rank
        counts = [all_covers(shape, m) for m in range(j+2)]
        assert counts[:-1] == [0]*(j+1) and counts[-1] > 0
        print(f"D={d} k={j} n={n} pairs=3^{n} maximal={token(count+1)} "
              f"min_slack={slack} rank={rank} covers={','.join(map(token,counts))}")
        if j < depth:
            shape.append(d*n+2)
            tab = restriction_step(tab, shape[-1])
            n *= shape[-1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for d in (2, 3, 4):
        raw_star(d, d+2)
    for d, k in ((2, 3), (3, 3), (7, 2), (100, 1)):
        exhaustive(d, k)
    print("PASS: all restrictions, extension states and covering tuples in each listed instance.")
