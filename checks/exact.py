"""Small exact checks for the arguments in paper.tex. Python 3.10+, no dependencies."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json


def check(condition):
    if not condition:
        raise ArithmeticError("exact check failed")


def compose(g, h):
    return tuple(g[j] for j in h)


def inverse(g):
    ret = [0] * len(g)
    for i, j in enumerate(g):
        ret[j] = i
    return tuple(ret)


def comm(g, h):
    return compose(inverse(compose(h, g)), compose(g, h))


def elementary(p, height, address):
    """Unit translation at a vertex. The most significant digit is the first."""
    power = p ** (height - len(address) - 1)
    start = sum(a * p ** (height - k - 1) for k, a in enumerate(address))
    return tuple(start + (i - start + power) % (p * power)
                 if start <= i < start + p * power else i for i in range(p**height))


def generate(degree, generators):
    identity = tuple(range(degree))
    seen, pending = {identity}, [identity]
    while pending:
        x = pending.pop()
        for g in generators:
            y = compose(g, x)
            if y not in seen:
                pending.append(y)
                seen.add(y)
    return seen


def normal_generators(gens, candidates):
    """Retain generators incrementally, closing under all given conjugations."""
    degree = len(gens[0])
    todo = list(candidates)
    subgroup, basis = {tuple(range(degree))}, []
    while todo:
        x = todo.pop()
        if x in subgroup:
            continue
        basis.append(x)
        subgroup = generate(degree, basis)
        todo.extend(compose(compose(g, x), inverse(g)) for g in gens)
    return basis, len(subgroup)


def wreath_series(p, h):
    gens = [elementary(p, h, (0,) * r) for r in range(h)]
    size = len(generate(p**h, gens))
    check(size == p**sum(p**r for r in range(h)))
    basis, sizes = gens, [size]
    while sizes[-1] > 1:
        basis, current = normal_generators(gens, (comm(x, g) for x in basis for g in gens))
        check(current < sizes[-1])
        sizes.append(current)
    indices = []
    for j, current in enumerate(sizes, 1):
        wanted = sum(min(p**r, j - 1) for r in range(h))
        check(size == current * p**wanted)
        indices.append(wanted)
    return indices


def alternate():
    """Use all vertices individually. Test every binary schedule through depth four."""
    cases = 0
    for h in range(2, 5):
        for bits in product((0, 1), repeat=h-1):
            gens = []
            for r, color in enumerate(bits, 1):
                for rest in product((0, 1), repeat=r-1):
                    gens.append(elementary(2, h, (color, *rest)))
            n = len(generate(2**h, gens))
            check(n == 2**(2**(h-1)-1))
            cases += 1
    return cases


def orbit_exhaustion():
    """Top swap with an arbitrary lift, two independent base elements in W2 x W2."""
    # The two slots are subtrees at the first level. Test inclusion of gamma_2(W2)^2.
    identity = tuple(range(8))
    swap = elementary(2, 3, ())
    u, v = elementary(2, 3, (0,)), elementary(2, 3, (0, 0))
    fixed = sorted(generate(8, [u, v, elementary(2, 3, (1,)), elementary(2, 3, (1, 0))]))
    check(len(fixed) == 64 and fixed[0] == identity)
    outside = [compose(swap, g) for g in fixed]
    elements = fixed + outside
    ind = {g: i for i, g in enumerate(elements)}
    mul = [[ind[compose(g, h)] for h in elements] for g in elements]
    z = comm(u, v)
    zz = compose(compose(swap, z), swap)
    k = {z, zz, compose(z, zz), identity}
    check(len(k) == 4 and k <= set(fixed))
    target = (1 << ind[z]) | (1 << ind[zz])
    def image(a, b, c):
        pending, seen = [0], 1
        ca, cb, cc = mul[a], mul[b], mul[c]
        while pending:
            w = pending.pop()
            for r in (ca[w], cb[w], cc[w]):
                if not (seen >> r) & 1:
                    seen |= 1 << r
                    pending.append(r)
        return seen
    counts = Counter()
    sizes = Counter()
    for i, x in enumerate(fixed):
        for j, y in enumerate(fixed):
            com = comm(x, y)
            check(com in k)
            # An orbit functional on the two central coordinates adds them modulo two.
            odd = com == z or com == zz
            for a in range(64, 128):
                group = image(a, i, j)
                contains = group & target == target
                if odd:
                    check(contains)
                counts[("odd" if odd else "even") + ("_in" if contains else "_out")] += 1
                sizes[group.bit_count()] += 1
    check(sum(counts.values()) == 64**3)
    return {"cases": sum(counts.values()), "outcomes": dict(counts), "orders": dict(sizes)}


def bits(x, n):
    return [(x >> i) & 1 for i in range(n)]


def table(vs, d):
    """Flatten the table of the scalar product of j bits."""
    t, length = 1, 1
    for v in vs:
        t = sum((t * b) << (i * length) for i, b in enumerate(bits(v, d)))
        length *= d
    return t


def mix(t, n, seed):
    """An invertible change of coordinates by transvections in characteristic two."""
    for k in range(6*n):
        seed = (1664525 * seed + 1013904223) % 2**32
        i = (seed >> 10) % n
        j = (i + 1 + ((seed >> 20) % (n-1))) % n
        t ^= ((t >> i) & 1) << j
    return t


def affine_tables():
    results = []
    # j=2, d=2. All nonzero bilinear forms on dimension two and every affine line.
    points = []
    for x in range(4):
        for y in range(4):
            points.append(sum(((x >> i) & (y >> k) & 1) << (2*i + k)
                              for i, k in product(range(2), repeat=2)))
    histogram = Counter()
    for m in range(1, 16):
        all_values = Counter()
        bil = [(x & m).bit_count() & 1 for x in points]
        for a, b, c, e in product(range(4), repeat=4):
            t = sum(bil[4*x+y] << k for k, (x,y) in
                    enumerate(product((a,b),(c,e))))
            all_values[t] += 1
        for u, v in combinations(range(16),2):
            histogram[all_values[u]+all_values[v]] += 1
    check(sum(histogram.values()) == 1800)
    # Larger grids. Count all inputs against every coset in each tested quotient.
    for j,s in [(2,3),(2,4),(3,2)]:
        d = 2*s
        n = d**j
        dist = Counter(table(vs, d) for vs in product(range(1 << d),repeat=j))
        factor = sum(d**r for r in range(j))
        maxima = []
        for seed in (None, 17, 2026):
            masses = Counter()
            for t, count in dist.items():
                code = t if seed is None else mix(t, n, seed)
                masses[code >> (s**j)] += count
            maxima.append(max(masses.values()))
        check(max(maxima) * (2**s) <= factor * sum(dist.values()))
        results.append({"arity": j, "s": s, "total": sum(dist.values()),
                        "largest_fibers": maxima})
    return {"lines": sum(histogram.values()),"largest_line": max(histogram),
            "line_denominator": 256, "grids": results}


def peaks():
    from fractions import Fraction
    tests = 0
    for p in (2,3,5,7):
        for j in range(2,1025):
            s = 0
            while p**s < j:
                s += 1
            loss = [Fraction((p-1)*sum(min(p**r, j-1) for r in range(l)),p**l)
                    for l in range(1,18)]
            check(max(loss) == 1-Fraction(1,p**s))
            check([i+1 for i,x in enumerate(loss) if x == max(loss)] ==
                  ([s,s+1] if p**s == j else [s]))
            tests += 1
    return tests


def run():
    out = {"lower_central_log_indices": {
               f"W({p},{h})": wreath_series(p,h)
               for p, h in [(2,1),(2,2),(2,3),(2,4),(3,2),(5,2)]},
           "masks": alternate(), "top_and_base": orbit_exhaustion(),
           "tensors": affine_tables(), "peaks": peaks()}
    result = json.dumps(out, indent=2, sort_keys=True)
    ref = Path(__file__).with_name("results.json")
    if ref.is_file():
        check(json.loads(result) == json.loads(ref.read_text(encoding="utf-8")))
    print(result)


if __name__ == "__main__":
    run()
