"""Exact finite checks for overlap recovery and interference."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import factorial, isqrt
import json


STATS = {}
NAMES = []
COUNT = 0


def require(condition, reason):
    global COUNT
    COUNT += 1
    if not condition:
        raise RuntimeError(reason)


def reject(name, test, *args):
    if name in NAMES:
        raise RuntimeError("repeated control " + name)
    label = "NC-%02d " % (len(NAMES) + 1) + name
    try:
        require(test(*args), label)
    except RuntimeError as exc:
        if exc.args != (label,):
            raise
        NAMES.append(name)
        return
    raise RuntimeError("undetected mutation " + name)


def claim(name, proposed, actual):
    reject(name, lambda a, b: a == b, proposed, actual)


def mul(values):
    result = 1
    for x in values:
        result *= x
    return result


def compose(g, h):
    return tuple(g[x] for x in h)


def inv(g):
    return tuple(g.index(i) for i in range(len(g)))


def cyclic(g):
    e = tuple(range(len(g)))
    out = [e]
    u = g
    while u != e:
        out.append(u)
        u = compose(u, g)
    return out


def cycles(g):
    seen = set()
    out = []
    for i in range(len(g)):
        if i not in seen:
            c = []
            while i not in seen:
                c.append(i)
                seen.add(i)
                i = g[i]
            out.append(tuple(c))
    return out


def group(n, generators):
    e = tuple(range(n))
    seen = {e}
    todo = [e]
    while todo:
        a = todo.pop()
        for b in generators:
            c = compose(a, b)
            if c not in seen:
                seen.add(c)
                todo.append(c)
    return frozenset(seen)


def conjugate(t, h):
    return compose(t, compose(h, inv(t)))


def representatives(n):
    sym = list(permutations(range(n)))
    initial = group(n, ())
    found = {initial}
    queue = [(initial, ())]
    while queue:
        h, gens = queue.pop()
        orbit = {frozenset(conjugate(t, a) for a in h) for t in sym}
        yield sorted(h), len(orbit)
        for g in sym:
            if g in h:
                continue
            more = gens + (g,)
            k = group(n, more)
            if k not in found:
                found.update(frozenset(conjugate(t, a) for a in k) for t in sym)
                queue.append((k, more))


# The splitting prime is larger than every degree squared in the sweep.
PRIME = 601


def dotmod(a, b):
    return sum(x * y for x, y in zip(a, b)) % PRIME


def kernel_vector(matrix, value):
    n = len(matrix)
    rows = [[(x - value * (i == j)) % PRIME for j, x in enumerate(row)]
            for i, row in enumerate(matrix)]
    pivots = []
    for col in range(n):
        k = len(pivots)
        r = next((i for i in range(k, n) if rows[i][col]), None)
        if r is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        scale = pow(rows[k][col], -1, PRIME)
        rows[k] = [(x * scale) % PRIME for x in rows[k]]
        for i in range(n):
            if i != k and rows[i][col]:
                v = rows[i][col]
                rows[i] = [(x - v * y) % PRIME for x, y in zip(rows[i], rows[k])]
        pivots.append(col)
    if len(pivots) != n - 1:
        return None
    free = next(i for i in range(n) if i not in pivots)
    vec = [0] * n
    vec[free] = 1
    for i, col in enumerate(pivots):
        vec[col] = (-rows[i][free]) % PRIME
    return vec


def real_part(mult):
    # Returns four times the real part, in the basis 1, sqrt(5).
    t = len(mult)
    if t == 5:
        x, y = mult[1] + mult[4], mult[2] + mult[3]
        return 4 * mult[0] - x - y, x - y
    table = {1: (4,), 2: (4, -4), 3: (4, -2, -2),
             4: (4, 0, -4, 0), 6: (4, 2, -2, -4, -2, 2)}
    return sum(a * b for a, b in zip(mult, table[t])), 0


def positive(pair):
    x, y = pair
    if y == 0:
        return x > 0
    if y > 0:
        return x >= 0 or 5 * y * y > x * x
    return x > 0 and x * x > 5 * y * y


def add_pairs(terms):
    x = y = 0
    for a, b in terms:
        x += a
        y += b
    return x, y


def characters(h):
    order = len(h)
    classes = []
    cls = {}
    for g in h:
        if g not in cls:
            c = sorted({conjugate(t, g) for t in h})
            cls.update((a, len(classes)) for a in c)
            classes.append(c)
    size = len(classes)
    # Multiplication by a generic element in the center.
    for seed in range(2, 50):
        mat = [[0] * size for c in classes]
        for i, c in enumerate(classes):
            for j, d in enumerate(classes):
                mat[i][j] = sum(pow(seed, cls[compose(c[0], inv(t))], PRIME)
                                for t in d) % PRIME
        vectors = []
        for root in range(PRIME):
            v = kernel_vector(mat, root)
            if v is not None:
                vectors.append(v)
        if len(vectors) == size:
            break
    require(len(vectors) == size, "class algebra did not split")
    gen = next(x for x in range(2, PRIME)
               if all(pow(x, 600 // p, PRIME) != 1 for p in (2, 3, 5)))
    data = []
    for v in vectors:
        # A simple eigenspace is a central idempotent line.
        f = {g: v[cls[g]] for g in h}
        a = sum(f[g] * f[inv(g)] for g in h) % PRIME
        norm = f[h[0]] * pow(a, -1, PRIME) % PRIME
        z = {g: f[g] * norm % PRIME for g in h}
        sq = z[h[0]] * order % PRIME
        dim = isqrt(sq)
        require(dim > 0 and dim * dim == sq, "idempotent degree")
        for c in classes:
            g = c[0]
            val = sum(z[t] * z[compose(inv(t), g)] for t in h) % PRIME
            require(val == z[g], "idempotent product")
        scale = order * pow(dim, -1, PRIME) % PRIME
        chi = {g: z[inv(g)] * scale % PRIME for g in h}
        re = {}
        real = True
        for c in classes:
            g = c[0]
            powers = cyclic(g)
            t = len(powers)
            require(600 % t == 0, "root order")
            root = pow(gen, 600 // t, PRIME)
            multiplicities = [sum(chi[u] * pow(root, -j * k, PRIME)
                                  for k, u in enumerate(powers)) * pow(t, -1, PRIME) % PRIME
                              for j in range(t)]
            require(sum(multiplicities) == dim, "cyclic restriction")
            real = real and all(multiplicities[j] == multiplicities[-j] for j in range(t))
            re.update((u, real_part(multiplicities)) for u in c)
        data.append((dim, real, re, chi))
    require(sum(d * d for d, _, _, _ in data) == order, "regular degree sum")
    for i, item in enumerate(data):
        for j, other in enumerate(data):
            inner = sum(item[3][g] * other[3][inv(g)] for g in h) % PRIME
            require(inner == (order if i == j else 0), "character inner product")
    return data


def partitions(n):
    words = [()]
    for _ in range(n):
        words = [w + (j,) for w in words for j in range(max(w, default=-1) + 2)]
    return words


def product_test(h, re, dim):
    n = len(h[0])
    for size in range(2, n - 1):
        for block in combinations(range(n), size):
            a = [g for g in h if all(g[i] == i for i in range(n) if i not in block)]
            b = [g for g in h if all(g[i] == i for i in block)]
            if min(len(a), len(b)) == 1 or len(a) * len(b) != len(h):
                continue
            if any(positive(re[g]) for g in a[1:] + b[1:]):
                continue
            if any(re[g][1] for g in h):
                continue
            if all(4 * dim * re[compose(g, k)][0] == re[g][0] * re[k][0]
                   for g in a for k in b):
                return True
    return False


def classify(h, dim, real, re, chi):
    n = len(h[0])
    off = all(not positive(re[g]) for g in h[1:])
    # Independently generate the normal closure of negative real entries.
    if len(h) > 1 and off:
        normal = group(n, [g for g in h if re[g] != (0, 0) and g != h[0]])
        require(len(normal) > 1, "missing negative support")
        require(len(h) - len(h) // len(normal) == (1 if real else 2) * dim * dim,
                "normal subgroup degree test")
        for g in h[1:]:
            a, b = re[g]
            require(b == 0 and a * (len(normal) - 1) == (-4 * dim if g in normal else 0),
                    "normal subgroup values")
    if len(h) == 1:
        return "constant"
    if off:
        return "nonpositive"
    if product_test(h, re, dim):
        return "product"
    for g in h[1:]:
        if positive(re[g]) and sum(len(c) > 1 for c in cycles(g)) == 1:
            return "cycle"
    for word in partitions(n):
        allowed = [g for g in h if all(word[i] == word[g[i]] for i in range(n))]
        for i, j in combinations(range(n), 2):
            if word[i] != word[j]:
                continue
            value = add_pairs(re[g] for g in allowed for x, y in ((i, j), (j, i)) if g[x] == y)
            if positive(value):
                return "partition"
    raise RuntimeError("unresolved action " + str((n, len(h), dim, re)))


def sweep():
    require(all(PRIME % k for k in range(2, isqrt(PRIME) + 1)), "splitting prime")
    table = []
    for n in range(1, 6):
        counts = dict(groups=0, classes=0, pairs=0, constant=0, nonpositive=0, product=0,
                      cycle=0, partition=0, directed=0, nonreal=0)
        for h, weight in representatives(n):
            counts["groups"] += weight
            counts["classes"] += 1
            for dim, real, re, chi in characters(h):
                what = classify(h, dim, real, re, chi)
                counts["pairs"] += weight
                counts[what] += weight
                counts["nonreal"] += weight * (not real)
                if real and what in ("constant", "nonpositive", "product"):
                    counts["directed"] += weight
        require(counts["groups"] == (1, 2, 6, 30, 156)[n - 1], "subgroup census")
        require(counts["classes"] == (1, 2, 4, 11, 19)[n - 1], "action census")
        table.append(counts)
    require([(r["pairs"], r["nonpositive"], r["product"], r["cycle"], r["partition"], r["directed"])
             for r in table] == [(1, 0, 0, 0, 0, 1), (3, 1, 0, 1, 0, 2),
                                 (13, 6, 0, 6, 0, 5), (95, 31, 3, 44, 16, 21),
                                 (617, 121, 45, 369, 81, 97)], "finite classification table")
    STATS["actions"] = table


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def mm(a, b):
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def outer(x, y):
    return [[u * v for v in y] for u in x]


def scaled(a, x):
    return [[v * x for v in row] for row in a]


def plus(a, b, sign=1):
    return [[u + sign * v for u, v in zip(r, s)] for r, s in zip(a, b)]


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def schatten_square(a):
    return sum(x * x for r in a for x in r)


def edge(a, i, j, x):
    a[i][j] = a[j][i] = x


def monomial(a, g):
    return mul(a[i][j] for i, j in enumerate(g))


def parity(g):
    return (-1) ** (len(g) - len(cycles(g)))


def perm(a, signed=False):
    return sum(monomial(a, g) * (parity(g) if signed else 1)
               for g in permutations(range(len(a))))


def det(a):
    return perm(a, True)


def kron(a, b):
    return [[x * y for x in r for y in s] for r in a for s in b]


def partial(a, size):
    n = len(a) // size
    return [[sum(a[i * size + k][j * size + k] for k in range(size))
             for j in range(n)] for i in range(n)]


def residual(a, b, x, t):
    return plus(mm(a, plus(eye(len(a)), x, -1)), scaled(mm(x, b), t), -1)


def cost(a, b, x, t):
    y = plus(eye(len(a)), x, -1)
    return tr(mm(transpose(y), mm(a, y))) + t * tr(mm(mm(x, b), transpose(x)))


def stochastic(rows):
    return all(sum(r) == 1 and min(r) >= 0 for r in rows)


def gram(rows):
    return mm(rows, transpose(rows))


def recovery_checks():
    p = [Q(3, 5), Q(4, 5)]
    q = [Q(4, 5), Q(-3, 5)]
    states = [outer(v, v) for v in ([1, 0], [0, 1], p, q)]
    a, b = states[0], states[2]
    z = scaled(eye(2), 0)
    require(plus(states[2], states[3]) == eye(2), "orthogonal pair")
    for t in (Q(1, 3), Q(1), Q(7, 2)):
        x = plus(a, scaled(mm(a, b), Q(t, 1 + t)), -1)
        require(residual(a, b, x, t) == z, "two support equation")
        u = [[Q(1, 7), Q(-2, 9)], [Q(3, 4), Q(1, 8)]]
        diff = cost(a, b, plus(x, u), t) - cost(a, b, x, t)
        require(diff == schatten_square(mm(a, u)) + t * schatten_square(mm(u, b)),
                "quadratic residual")
        require(cost(a, b, x, t) == Q(9 * t, 25 * (1 + t)), "scalar minimum")
    claim("discard right kernel column", residual(a, states[1], z, 1), z)
    claim("swap Sylvester factors", residual(a, b, transpose(x), t), z)
    claim("drop right residual penalty", diff, schatten_square(mm(a, u)))
    claim("replace minimum by affine interpolation", cost(a, b, x, t), Q(9 * t, 25))
    w = [p[0], 0, 0, p[1]]
    joint = outer(w, w)
    s = partial(joint, 2)
    root_inv = [[Q(5, 3), 0], [0, Q(5, 4)]]
    require(mm(root_inv, mm(s, root_inv)) == eye(2), "marginal whitening")
    average_root = kron(scaled(eye(2), Q(1, 2)), joint)
    # Use the unnormalized mixture I tensor joint for the recovery.
    source = scaled(average_root, 2)
    whiten = kron(eye(2), root_inv)
    for label in states:
        original = kron(label, joint)
        marginal = partial(original, 2)
        lift = kron(mm(whiten, mm(marginal, whiten)), eye(2))
        require(mm(source, mm(lift, source)) == original, "singular recovery")
    claim("omit marginal whitening", mm(source, mm(kron(marginal, eye(2)), source)), original)
    claim("forget tensor factor in marginal", tr(kron(marginal, eye(2))), 1)
    white = outer([1, 0, 0, 1], [1, 0, 0, 1])
    claim("assume whitened commutation", mm(white, kron(s, eye(2))), mm(kron(s, eye(2)), white))
    reject("negative channel entry", stochastic, [[2, -1], [0, 1]])
    reject("lost output trace", stochastic, [[Q(1, 2), 0], [0, 1]])
    r = [Q(3, 5), Q(4, 5)]
    u = [Q(4, 5), Q(3, 5)]
    h = sum(x * y for x, y in zip(r, u))
    tv = sum(abs(x * x - y * y) for x, y in zip(r, u))
    require(h == Q(24, 25) and Q(tv, 2) ** 2 == 1 - h * h, "binary midpoint")
    claim("squared classical deficit as error", Q(tv, 2), (1 - h * h) ** 2)
    claim("midpoint with missing factor two", Q(tv, 2), tv)
    eta = Q(1, 17)
    erased = [[1, eta], [eta, 1]]
    require(perm(erased) - 1 == eta ** 2, "common erasure")
    claim("linear small collision estimate", eta, perm(erased) - 1)
    # Classical alpha one third, shared coordinate masses 1 and 1 over 64.
    directed = [[1, Q(1, 16)], [Q(1, 4), 1]]
    require(perm(directed) - 1 == Q(1, 64), "ordered product")
    claim("classical symmetry at one third", directed[0][1], directed[1][0])
    claim("square just one arrow", perm(directed) - 1, directed[1][0] ** 2)
    claim("individual arrow bounded by square root", directed[1][0] ** 2 <= perm(directed) - 1, True)
    t, c = Q(20, 101), Q(99, 101)
    require(t * t + c * c == 1, "unit tilt")
    vecs = [[c, 0, t], [c, 0, -t], [0, c, t], [0, c, -t]]
    out = [[x * x for x in row] for row in gram(vecs)]
    inp = [[x if i // 2 == j // 2 else 0 for j, x in enumerate(row)]
           for i, row in enumerate(out)]
    gap = perm(out) - perm(inp)
    require(4 * t ** 8 <= gap <= 24 * t ** 8, "four flags order")
    require(out[0][1] == (1 - 2 * t * t) ** 2 and out[0][2] == t ** 4, "tilt exponents")
    lower = Q(1, 2) * c * t
    require(2 < Q(3, 2) ** 2 and lower ** 4 > gap, "four state separation")
    claim("four label fourth power bound with unit constant", lower ** 4 <= gap, True)
    claim("count only two cycles", gap, 4 * t ** 8)
    claim("assign both twists independent output directions", 32 * c * c * t * t, (8 * c * t) ** 2)
    claim("flag removal preserves cross affinity", inp[1][3], out[1][3])
    # The symmetric Taylor coefficients of the binary example.
    coeff = Q(1)
    even = []
    for k in range(1, 9):
        coeff *= Q(1 - 2 * k, 2 * k)
        if k % 2 == 0:
            even.append(coeff)
    require(even[:2] == [Q(3, 8), Q(35, 128)] and all(x > 0 for x in even),
            "binary even terms")
    claim("lose normalization of eigenprojections", even[0], Q(-1, 8))
    claim("binary leading permanent coefficient", 2 * even[0], even[0])
    # At x=7/25 we test the algebraic identity in (10), which extends
    # beyond the proof's truncation range x < 1/4. The two square roots
    # share a factor of sqrt(2), so the squared average is rational.
    x = Q(7, 25)
    square = Q(1, 4) * (Q(1, 1 + x) + Q(1, 1 - x) + Q(50, 24))
    require(square == Q(1225, 1152), "binary spectral formula")
    claim("binary flags give exact preservation", (1 - x) ** 2 * square, (1 - x) ** 2)
    # A three-label tilt at t=1/16, with the third label of weight t.
    t = Q(1, 16)
    A = [[1, 1 - t * t, 0], [1 - t * t, 1, 0], [0, 0, 1]]
    B = [row[:] for row in A]
    edge(B, 0, 2, t * t * Q(1, 4))
    require(perm(B) - perm(A) == t ** 5, "third label rare direction")
    require(2 * Q(t, 16) + 2 * t * t + 2 * t * Q(1, 4) < 2 * t, "pinning")
    claim("three state exponent four in tilt", perm(B) - perm(A), t ** 4)
    claim("permit free use of rare direction", Q(t, 16) >= t, True)
    prev, curr = 1, 1
    for size in range(2, 8):
        path = eye(size)
        for i in range(size - 1):
            edge(path, i, i + 1, eta ** 2)
        prev, curr = curr, curr + eta ** 4 * prev
        require(perm(path) == curr, "matching recurrence")
    claim("neglect disjoint path matchings", curr, 1 + 6 * eta ** 4)
    n = 9
    pairs = list(combinations(range(n), 2))
    rows = [[Q(int(i in e), n - 1) for e in pairs] for i in range(n)]
    require(stochastic(rows), "uniform pair channel")
    success = Q(sum(max(col) for col in transpose(rows)), n)
    require(success == Q(1, 2), "ambiguous posterior")
    claim("recover label from unordered pair", success, 1)
    claim("uniform unit pair-gap bound independent of size", (2 - 2 * success) ** 4 <= Q(1, n - 1), True)
    affinity = Q(9, 25)
    root = Q(3, 5)
    require(root * root - affinity ** 2 == Q(144, 625), "fidelity blind spot")
    claim("identify affinity with root fidelity", affinity, root)
    claim("root permanent detects lost coherence", perm([[1, root], [root, 1]]) -
          perm([[1, p[0]], [p[0], 1]]), Q(144, 625))
    posterior = scaled(plus(scaled(states[0], 25), scaled(states[2], 9)), Q(1, 34))
    k = det(posterior)
    require(k == Q(144, 1156) and tr(posterior) == 1, "posterior determinant")
    smax = 1 - Q(17, 25) * k
    require(2 * (1 - smax ** 80) > Q(199, 100), "product posterior bound")
    claim("rank one posterior after first outcome", k, 0)
    claim("fixed one unit recovery ceiling", 2 * (1 - smax ** 80) <= 1, True)
    STATS["recovery"] = {"path_sizes": 6, "tensor_words_exponent": 80,
                         "sharp_classical": "1/2", "sharp_binary": "1/4",
                         "sharp_from_four": "1/8"}


def covered(h, support):
    answer = set()
    for g in h:
        used = {tuple(sorted((i, j))) for i, j in enumerate(g) if i != j}
        for e in used:
            if used - {e} <= support:
                answer.add(e)
    return answer


def statistic(a, h, char):
    return sum(char[g] * monomial(a, g) for g in h)


def flip(n, *pairs):
    a = list(range(n))
    for i, j in pairs:
        a[i], a[j] = a[j], a[i]
    return tuple(a)


def shift(n, k):
    return tuple((i + k) % n for i in range(n))


def block(g, h):
    return g + tuple(len(g) + i for i in h)


def affine(prime):
    return {tuple((a * x + b) % prime for x in range(prime))
            for a in range(1, prime) for b in range(prime)}


def fixed(g):
    return sum(i == j for i, j in enumerate(g))


def check_real_class_function_moments(h, c):
    # Check conjugacy invariance, unit norm and zero mean on the illustrated
    # real tables. The manuscript proves irreducibility by representation
    # theory. The n <= 5 census uses exact splitting-field idempotent
    # convolution in characters().
    return (sum(x * x for x in c.values()) == len(h) and sum(c.values()) == 0 and
            all(c[conjugate(t, g)] == c[g] for t in h for g in h))


def split_group_controls():
    h = sorted(permutations(range(3)))
    standard = {g: fixed(g) - 1 for g in h}
    trivial = {g: 1 for g in h}
    sign = {g: parity(g) for g in h}
    a = eye(3)
    j = [[1] * 3 for _ in range(3)]
    pair = eye(3)
    edge(pair, 0, 1, 1)
    require(check_real_class_function_moments(h, standard), "standard character")
    claim("trivial decreases after pair merge", perm(pair) <= perm(a), True)
    claim("alternating increases under erasure", det(j) >= det(a), True)
    claim("standard is increasing", statistic(j, h, standard) >= statistic(a, h, standard), True)
    claim("pair merge strictly lowers standard sector", statistic(pair, h, standard) < 2, True)
    claim("unnormalized standard character statistic", statistic(a, h, standard), 1)
    claim("constant term absent from trivial statistic", statistic(a, h, trivial), 0)
    bad = dict(standard)
    bad[flip(3, (0, 1))] = 1
    reject("alter a transposition trace", check_real_class_function_moments, h, bad)
    path = eye(3)
    edge(path, 0, 1, Q(1, 8))
    edge(path, 1, 2, Q(1, 8))
    closed = [row[:] for row in path]
    edge(closed, 0, 2, Q(1, 128))
    require(det(closed) > det(path), "alternating opening")
    claim("sign universally decreases", statistic(closed, h, sign) <= statistic(path, h, sign), True)
    # Binary stochastic rank gain, with the common middle radical paired.
    rows = [[Q(49, 100), Q(1, 2), Q(1, 100)], [Q(1, 100), Q(1, 2), Q(49, 100)]]
    require(stochastic(rows), "rank example channel")
    affinity = plus(scaled(gram([[7, 1], [5, 5], [1, 7]]), Q(1, 100)), scaled(j, Q(1, 2)))
    require(det(affinity) == Q(9, 1250), "binary rank gain")
    claim("binary alphabet keeps rank under randomization", det(affinity), 0)
    c3 = group(3, [shift(3, 1)])
    full = set(combinations(range(3), 2))
    empty = covered(c3, set())
    require(not empty and covered(c3, full) == full, "transitive action")
    masked = {g: 1 for g in c3}
    claim("transitive group certifies orthogonal pair", statistic(pair, c3, masked) > 1, True)
    claim("missing transposition destroys dense guarantee", covered(c3, full), empty)
    claim("require the closing edge already present", (0, 2) in covered(c3, full - {(0, 2)}), False)
    small = group(3, [flip(3, (0, 1))])
    claim("intransitive dense recovery", covered(small, full), full)
    dense = [[1, 1, Q(3, 5)], [1, 1, Q(3, 5)], [Q(3, 5), Q(3, 5), 1]]
    claim("erase different positive orbits changes statistic",
          statistic(dense, small, trivial) != statistic(j, small, trivial), True)
    # Directed three-cycle from separate atoms with small masses 1/8, 1/64.
    oriented = eye(3)
    for i in range(3):
        oriented[i][(i + 1) % 3] = Q(1, 32)
        oriented[(i + 1) % 3][i] = Q(1, 16)
    imaginary_weight = monomial(oriented, shift(3, 1)) - monomial(oriented, shift(3, 2))
    require(imaginary_weight != 0, "complex cyclic orientation")
    claim("complex cyclic cancellation on directed arrays", imaginary_weight, 0)
    claim("symmetric orientation doubles imaginary part", monomial(closed, shift(3, 1)),
          -monomial(closed, shift(3, 2)))
    offdiag = [[0, 1], [1, 0]]
    require(det(offdiag) == -1, "cube diagonal")
    claim("arbitrary diagonal range", det(offdiag) >= 0, True)
    n4 = list(permutations(range(4)))
    a4 = [g for g in n4 if parity(g) == 1]
    char = {g: fixed(g) - 1 for g in a4}
    require(check_real_class_function_moments(a4, char), "even action degree four")
    claim("all nonidentity affine values strictly negative", max(char[g] for g in a4[1:]) < 0, True)
    double = flip(4, (0, 1), (2, 3))
    both = eye(4)
    edge(both, 0, 1, 1)
    edge(both, 2, 3, 1)
    char22 = {g: sum({g[i], g[k]} == {i, k} for i, k in combinations(range(4), 2))
              - fixed(g) for g in n4}
    require(check_real_class_function_moments(n4, char22) and char22[double] == 2, "subset difference")
    claim("zero transposition trace suffices", statistic(both, n4, char22) <= 2, True)
    claim("standard degree four decreases", fixed(flip(4, (1, 2))) - 1 <= 0, True)
    product_group = group(4, [flip(4, (0, 1)), flip(4, (2, 3))])
    linear = {g: parity(g) for g in product_group}
    trail = eye(4)
    edge(trail, 0, 1, Q(2, 5))
    edge(trail, 2, 3, Q(1, 3))
    require(statistic(trail, product_group, linear) == (1 - Q(4, 25)) * (1 - Q(1, 9)),
            "external product")
    claim("positive double move forbids decrease", linear[double] <= 0, True)
    claim("replace product by sum of losses", statistic(trail, product_group, linear),
          1 - Q(4, 25) - Q(1, 9))
    d8 = group(4, [shift(4, 1), flip(4, (0, 2))])
    char = {g: 2 if g == shift(4, 0) else -2 if g == shift(4, 2) else 0 for g in d8}
    require(check_real_class_function_moments(d8, char), "dihedral plane")
    claim("dihedral rotations all give zero", char[shift(4, 2)], 0)
    one = {compose(shift(4, k), t): (-1) ** (k + i)
           for k in range(4) for i, t in enumerate((shift(4, 0), flip(4, (0, 2))))}
    require(check_real_class_function_moments(d8, one), "dihedral line")
    claim("dihedral line decreases on paired merge", statistic(both, d8, one) <= 1, True)
    # Check the binomial tail for four exponents.
    for beta in (Q(1, 2), Q(1, 3), Q(2, 3), Q(3, 5)):
        tail, total = 1, 0
        for k in range(1, 13):
            bj = Q(tail * beta, k)
            total += bj
            tail *= 1 - Q(beta, k)
            require(total + tail == 1 and tail > 0, "polynomial tail")
    claim("tail vanishes at finite cutoff", tail, 0)
    # Illustrative scalar polynomial check: average 2x with weight 1+x
    # on [-1, 1]. This is not a generated violating row of Theorem 10.
    moment = lambda k: Q(1, k + 1) if k % 2 == 0 else 0
    weighted = Q(2 * (moment(1) + moment(2)), moment(0) + moment(1))
    require(weighted == Q(2, 3), "illustrative scalar derivative moment")
    claim("drop odd part of localizing weight", weighted, 2 * moment(1))
    claim("symmetric derivative counts arrow only once", weighted, Q(1, 3))
    STATS["reality"] = "oriented_cyclic_and_real_tests"


def higher_actions():
    degrees = {}
    for p in (2, 3, 5, 7):
        h = affine(p)
        char = {g: fixed(g) - 1 for g in h}
        require(len(h) == p * (p - 1) and check_real_class_function_moments(h, char), "affine action")
        require(sum(v == -1 for v in char.values()) == p - 1, "nonzero translations")
        degrees[str(p)] = len(h)
    claim("affine exceptional degree equals orbit size", max(char.values()), 7)
    claim("translation subgroup order from character degree alone", len(h) - 6 ** 2, 7)
    # Two triangular blocks and a block exchange on six letters.
    p, q, r = shift(3, 1), shift(3, 0), flip(3, (0, 1))
    base = group(6, [block(p, q), block(q, p), block(r, q), block(q, r)])
    swap = shift(6, 3)
    extension = group(6, [block(p, q), block(r, q), swap])
    require(len(base) == 36 and len(extension) == 72, "block actions")
    char = {g: (fixed(g[:3]) - 1) * (sum(g[i] == i for i in range(3, 6)) - 1) for g in base}
    require(check_real_class_function_moments(base, char), "two standard factors")
    claim("exchange lies in direct product", swap in base, True)
    claim("two three-cycles have negative tensor trace", char[block(p, p)] < 0, True)
    diag = group(6, [block(p, p), block(r, r)])
    require(len(diag) == 6, "diagonal copy")
    claim("diagonal action contains separate rotations", block(p, q) in diag, True)
    binary = group(6, [flip(6, (0, 1), (2, 3)), flip(6, (2, 3), (4, 5))])
    matched = eye(6)
    edge(matched, 0, 1, 1)
    edge(matched, 4, 5, 1)
    signs = {g: -1 if g[2] != 2 else 1 for g in binary}
    require(check_real_class_function_moments(binary, signs), "even binary code")
    claim("intersecting minimal words with negative signs suffice",
          statistic(matched, binary, signs) <= 1, True)
    # Left multiplication by the two quaternion generators on signed basis units.
    a = (2, 3, 1, 0, 6, 7, 5, 4)
    b = (4, 5, 7, 6, 1, 0, 2, 3)
    quats = group(8, [a, b])
    center = compose(a, a)
    require(len(quats) == 8 and center == compose(b, b) and
            compose(b, a) == compose(center, compose(a, b)), "quaternion relations")
    ch = {g: 2 if g == tuple(range(8)) else -2 if g == center else 0 for g in quats}
    require(check_real_class_function_moments(quats, ch), "quaternion degree two")
    claim("commuting quaternion generators", compose(a, b), compose(b, a))
    claim("faithful quaternion linear sign on central square",
          all(v * v == -1 for v in (1, -1)), True)
    # The two-square subdirect action, including its asymmetric obstruction.
    sub = {block(shift(4, i), shift(4, j)): (-1) ** ((i + j) // 2)
           for i in range(4) for j in range(4) if (i - j) % 2 == 0}
    require(check_real_class_function_moments(sub, sub) and len(sub) == 8, "subdirect character")
    sym = eye(8)
    arrow = eye(8)
    for start, step in ((0, 1), (4, -1)):
        for i in range(4):
            x = i + start
            y = start + (i + step) % 4
            edge(sym, x, y, Q(1, 8))
            arrow[x][y] = Q(1, 16)
            arrow[y][x] = Q(1, 32)
    require(statistic(sym, sub, sub) == 1, "fold rotations")
    require(statistic(arrow, sub, sub) == 1 + (Q(1, 16) ** 4 - Q(1, 32) ** 4) ** 2,
            "asymmetric subdirect witness")
    claim("real character makes both domains equivalent", statistic(arrow, sub, sub) <= 1, True)
    claim("four nonzero oriented terms survive folding", statistic(sym, sub, sub) > 1, True)
    claim("orbit projections force product group", len(sub), 16)
    # Elementary abelian translations on eight points, with a positive kernel element.
    e8 = {tuple(i ^ k for i in range(8)): (-1) ** (k % 2) for k in range(8)}
    m = eye(8)
    for i in range(8):
        edge(m, i, i ^ 2, 1)
    require(check_real_class_function_moments(e8, e8) and statistic(m, e8, e8) == 2, "regular binary action")
    claim("all exponent two actions decrease", statistic(m, e8, e8) <= 1, True)
    STATS["larger_actions"] = {"affine_orders": degrees, "six": [len(base), len(extension), len(diag), len(binary)],
                               "eight": [len(quats), len(sub), len(e8)]}


def phased_path(m, end):
    a = eye(m)
    for i in range(m - 1):
        edge(a, i, i + 1, Q(1, 8))
    edge(a, 0, m - 1, end)
    return a


def test_matrix(a, eps, weight):
    return plus(eye(len(a)), scaled(a, -eps * weight))


def coeffs(a):
    # Extract all three coefficients in the closing entry. Every
    # permutation uses that undirected edge at most twice.
    ans = [0, 0, 0]
    n = len(a)
    for g in permutations(range(n)):
        v = 1
        k = 0
        for i, j in enumerate(g):
            if abs(i - j) == n - 1:
                k += 1
            else:
                v *= a[i][j]
        ans[k] += parity(g) * v
    return ans


def complex_mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def complex_pair(z):
    return z[0], -z[1]


def complex_product(values):
    a = (1, 0)
    for v in values:
        a = complex_mul(a, v)
    return a


def repeated(a, counts):
    labels = [i for i, k in enumerate(counts) for _ in range(k)]
    return [[a[i][j] for j in labels] for i in labels]


def reciprocal_checks(a):
    n = len(a)
    indices = list(product(range(3), repeat=n))
    factorials = {r: mul(factorial(x) for x in r) for r in indices}
    series = {r: Q(perm(repeated(a, r)), factorials[r]) for r in indices}
    minors = {r: (-1) ** sum(r) * det(repeated(a, r)) for r in product(range(2), repeat=n)}
    for r in indices:
        value = 0
        for mask, d in minors.items():
            k = tuple(x - y for x, y in zip(r, mask))
            if min(k) >= 0:
                value += d * series[k]
        require(value == int(sum(r) == 0), "inverse determinant series")
    return series


def gaussian_checks():
    for n in range(3, 8):
        path = phased_path(n, 0)
        h = Q(1, 8)
        # A negative closing phase is used independently for both signs.
        for eps in (-1, 1):
            z = Q(1, 3) if eps == 1 else 1
            test = test_matrix(path, eps, z)
            co = coeffs(test)
            require(co[1] * (-eps * z) == -2 * (eps * z) ** n * h ** (n - 1),
                    "cycle linear determinant term")
            require(co[2] == -det([row[1:-1] for row in test[1:-1]]), "pair complement")
            for phase in (-1, 1):
                delta = Q(1, 64 ** n)
                close = -eps * z * delta * phase
                change = co[1] * close + co[2] * close * close
                require((change < 0) == (phase * eps ** n > 0), "transform phase test")
        for phase in (-1, 1):
            total = 0
            for g in permutations(range(n)):
                if (g[0] == n - 1) + (g[n - 1] == 0) == 1:
                    total += monomial(phased_path(n, phase), g)
            require(total == 2 * phase * h ** (n - 1), "permanent linear coefficient")
    a = phased_path(3, 0)
    d = Q(1, 1024)
    b = phased_path(3, d)
    bad = phased_path(3, -d)
    det0 = det(test_matrix(a, -1, 1))
    det1 = det(test_matrix(b, -1, 1))
    require(det1 - det0 == Q(15, 524288), "odd cycle reversal")
    claim("odd cycle no-count increase", Q(1, det1) >= Q(1, det0), True)
    claim("frustrated triad permanent increase", perm(bad) >= perm(a), True)
    claim("delete reverse orientation in full moment", perm(b) - perm(a), d * d + d * Q(1, 64))
    claim("omit quadratic closing term", det1 - det0, d * Q(1, 32))
    claim("odd cycle sign independent of transform", det(test_matrix(bad, -1, 1)) > det0, True)
    pair = [[1, Q(1, 4)], [Q(1, 4), 1]]
    for eps in (1, -1):
        r = Q(1, 4)
        inc = Q(1, det(test_matrix(pair, eps, r))) - Q(1, det(test_matrix(eye(2), eps, r)))
        require(inc >= Q(r * r, (1 + 2 * r) ** 4) * Q(1, 16), "transform stability")
    claim("zero real long cycle removes pair detection", perm(pair), 1)
    claim("negative transform universally decreases", inc <= 0, True)
    qform = lambda a, v: mm([v], mm(a, transpose([v])))[0][0]
    claim("lift diagonal order to all matrix tests", qform(pair, [1, -1]) >= 2, True)
    claim("reverse full covariance order", qform(pair, [1, 1]) <= 2, True)
    hidden = eye(3)
    edge(hidden, 0, 2, Q(1, 4))
    claim("partial mode reads omitted edge", perm(repeated(hidden, (1, 1, 0))) > 1, True)
    raw = [[1, 1, -1], [1, 1, 1], [-1, 1, 1]]
    claim("every phase choice preserves positivity", det(raw) >= 0, True)
    claim("include singular boundary as positive interior", det(test_matrix([[1, 1], [1, 1]], 1, Q(1, 2))) > 0, True)
    u = (Q(3, 5), Q(4, 5))
    v = (Q(5, 13), Q(-12, 13))
    one = (1, 0)
    p = [u, u, (0, 1)]
    gauge = [one, v, u]
    changed = [complex_product((complex_pair(gauge[i]), p[i], gauge[(i + 1) % 3])) for i in range(3)]
    require(complex_product(changed) == complex_product(p) == (Q(-24, 25), Q(-7, 25)),
            "phase gauge invariance")
    claim("single edge phase is invariant", p[0], changed[0])
    claim("pair magnitudes determine triad", complex_product(p)[0], complex_product([one] * 3)[0])
    claim("purely imaginary phase contributes linearly", complex_product([one, one, (0, 1)])[0], 1)
    series = reciprocal_checks(b)
    directed = [[1, Q(1, 8), 0], [Q(1, 4), 1, Q(1, 5)], [Q(1, 10), Q(1, 6), 1]]
    seq = reciprocal_checks(directed)
    claim("forget repetition factorials", series[(2, 1, 1)], perm(repeated(b, (2, 1, 1))))
    claim("symmetrize directed cycle coefficients", seq[(1, 1, 1)], perm(plus(directed, transpose(directed))) * Q(1, 8))
    # One circular amplitude duplicated twice has a divergent inverse
    # moment when the two exponents sum to one.
    exponents = (Q(2, 5), Q(3, 5))
    claim("marginal exponents guarantee joint integrability", sum(exponents) < 1, True)
    # Integral of (2t - 1)^2 on the unit interval and dyadic lower masses.
    second = Q(4, 3) - 2 + 1
    require(second == Q(1, 3), "Haar second moment")
    claim("unitary permanent has constant modulus", second, 1)
    lengths = [Q(1, 2 ** (k + 1)) for k in range(1, 17)]
    lower = sum(Q(length, 4 * length) for length in lengths)
    require(lower == 4, "dyadic inverse mass")
    claim("inverse endpoint bounded by determinant moment", lower <= 1, True)
    STATS["gaussian"] = {"lengths": [3, 4, 5, 6, 7], "reciprocal_coefficients": len(series) + len(seq)}


def mixed_score(states):
    n = len(states)
    result = 0
    for g in permutations(range(n)):
        term = 1
        for cyc in cycles(g):
            a = eye(len(states[0]))
            for i in cyc:
                a = mm(a, states[i])
            term *= tr(a)
        result += term
    return result


def fifth_root_permanent(matrix):
    # Each entry lists the exponents in a sum of fifth roots, with
    # multiplicity. Expand permutation products modulo X^5 - 1.
    n = len(matrix)
    total = [0] * 5
    for g in permutations(range(n)):
        term = [1, 0, 0, 0, 0]
        for i, j in enumerate(g):
            powers = matrix[i][j]
            term = [sum(term[(k - e) % 5] for e in powers) for k in range(5)]
        total = [a + b for a, b in zip(total, term)]
    # Reduce modulo Phi_5 by replacing X^4 with -(1 + X + X^2 + X^3).
    # Each diagonal entry counts the squared norm of its unnormalized
    # vector. Row and column normalization divide by their product.
    scale = mul(len(matrix[i][i]) for i in range(n))
    return tuple(Q(c - total[4], scale) for c in total[:4])


def optical_checks():
    for n in range(2, 7):
        denom = n ** n
        rows = eye(n)
        orth = [outer(v, v) for v in rows]
        single = [orth[0]] * n
        mixed = [scaled(eye(n), Q(1, n))] * n
        const = mul(range(n, 2 * n))
        require(perm(gram(rows)) == 1 and perm([[1] * n for _ in rows]) == factorial(n),
                "balanced pure endpoints")
        if n <= 4:
            require(mixed_score(orth) == 1 and mixed_score(single) == factorial(n),
                    "orthogonal and merged")
            require(mixed_score(mixed) == Q(const, denom), "mixed cycle trace")
        require(sum(Q(1, n ** (n - len(cycles(g)))) for g in permutations(range(n))) == Q(const, denom),
                "maximally mixed cycle count")
        require(1 < Q(const, denom) < factorial(n), "mixed strict directions")
    a, b = [1, 0], [Q(3, 5), Q(4, 5)]
    pure = [outer(v, v) for v in (a, b)]
    vec = [sum(x, []) for x in pure]
    pur = gram(vec)
    mix = mixed_score(pure)
    same = mixed_score([scaled(eye(2), Q(1, 2))] * 2)
    require(pur[0][1] == Q(9, 25) and mix == Q(34, 25) and same == Q(3, 2),
            "two photon comparison")
    claim("mixed always below canonical", mix <= perm(pur), True)
    claim("mixed always above canonical", same >= 2, True)
    claim("mixed universally increases under dephasing", same >= mixed_score([pure[0]] * 2), True)
    claim("mixed universally decreases under erasure", mixed_score([pure[0]] * 2) <= 1, True)
    claim("apply noise to only one purification half", same, 2)
    claim("replace specified balanced port by any port", Q(mix, 4), Q(mix, 2))
    claim("count two input permutations as orthogonal after bunching", Q(mix, 4), Q(1, 4))
    h = list(permutations(range(3)))
    example = gram([a, b, [Q(4, 5), Q(3, 5)]])
    doubled = sum(mul(example[i][j] for i, j in zip(g, t)) for g in h for t in h)
    require(doubled == 6 * perm(example), "relative permutation count")
    sym = Q(perm(example), 6)
    alt = Q(det(example), 6)
    std = Q(2 * sum((fixed(g) - 1) * monomial(example, g) for g in h), 6)
    require(sym + alt + std == 1 and alt == 0 and std > 0, "sector normalization")
    claim("dimension rather than squared dimension on normalized sector", sym + alt + Q(std, 2), 1)
    claim("balanced port probability equals symmetric sector", Q(perm(example), 27), sym)
    claim("binary tensor has alternating component", alt > 0, True)
    claim("Poisson ordinary powers are factorial powers", factorial(2) + factorial(1), factorial(2))
    claim("no count probability equals reciprocal of permanent", Q(1, det(plus(eye(3), example))), Q(1, perm(example)))
    # Omit the five factors of 1/sqrt(2) until Gram normalization.
    # Coordinates are powers of omega, with None denoting a zero entry.
    vectors = [(0, None), (None, 0)] + [(0, j) for j in range(5)]
    output = [[[(y - x) % 5 for x, y in zip(u, v) if x is not None and y is not None]
               for v in vectors] for u in vectors]
    # Tensoring each vector with its conjugate gives A times conjugate(A)
    # entrywise. Discarding the second factor leaves the output vectors.
    tensor = [[[(a - b) % 5 for a in entry for b in entry] for entry in row]
              for row in output]
    after = fifth_root_permanent(output)
    before = fifth_root_permanent(tensor)
    require(after == (45, 0, 0, 0), "seven-vector output permanent")
    require(before == (Q(6185, 128), 0, 0, 0), "seven-vector input permanent")
    drop = before[0] - after[0]
    require(drop == Q(425, 128) > 0, "strict seven-vector permanent decrease")
    p_in, p_out = Q(before[0], 7 ** 7), Q(after[0], 7 ** 7)
    require(p_in - p_out == Q(425, 128 * 7 ** 7), "balanced-port probability decrease")
    STATS["optics"] = {"balanced_sizes": [2, 3, 4, 5, 6], "sector_action": 3,
                       "seven_photons": {"input_permanent": str(before[0]),
                                         "output_permanent": str(after[0]),
                                         "probability_drop": str(p_in - p_out)}}
    return p_in, p_out



def localization_checks():
    # Noncommuting positive H,L with spectral projection of L - eta H
    # onto the first coordinate. The discarded off-block term is positive.
    for eta in (Q(1), Q(1, 4), Q(1, 16)):
        h = [[2, 1], [1, 4]]
        l = [[1 + 2 * eta, eta], [eta, 2 * eta]]
        require(det(h) > 0 and det(l) > 0, "localization positive matrices")
        require(plus(l, scaled(h, eta), -1) == [[1, 0], [0, -2 * eta]], "cut projection")
        g = plus(mm(plus(h, l), plus(h, l)), mm(h, h), -1)
        compressed = l[0][0] ** 2 + 2 * l[0][0] * h[0][0]
        require(g[0][0] - compressed == (1 + Q(2, eta)) * eta ** 2,
                "spectral compression remainder")
        require(eta * (l[0][0] + h[0][0]) ** 2 <= 9 * g[0][0], "localized trace estimate")
        require(mm(h, l) != mm(l, h), "noncommuting compression")
    claim("delete localization remainder", g[0][0], compressed)
    claim("replace operator square difference by square of difference", g, mm(l, l))
    # All fractions here are exponents. Check both integral ranges and
    # the geometric mean at nonsymmetric alpha.
    for beta in (Q(1, 3), Q(1, 2), Q(2, 5), Q(4, 5)):
        right = (Q(1, 2) + Q(beta, 2), 1 - Q(beta, 2))
        left = (1 + Q(beta - 1, 2), Q(1, 2) - Q(beta - 1, 2))
        dual = (Q(2 - beta, 2), Q(1 + beta, 2))
        require(left == right and all(x + y == Q(3, 2) for x, y in zip(left, dual)),
                "integral split exponents")
    require(Q(1, 10) * Q(1, 2) + Q(3, 20) == Q(1, 5), "triangle interpolation")
    require(Q(1, 8) == Q(1, 5) * (1 - Q(3, 8)), "dyadic exponent")
    require(3 ** 8 * 2 ** 3 < 4 ** 8 and 12 ** 5 < 24 ** 4, "uniform constants")
    claim("use same directed exponent on both sides", left, dual)
    claim("suppress dyadic loss of three eighths", Q(1, 8), Q(1, 5))
    # Match the marked directed arrow against both full triangle products.
    tested = 0
    for entries in product((Q(1, 16), Q(1, 8), Q(1, 4)), repeat=3):
        before = eye(3)
        after = eye(3)
        for i, v in enumerate(entries):
            j = (i + 1) % 3
            after[i][j], after[j][i] = v, Q(v, 2)
            before[i][j], before[j][i] = Q(v, 2), Q(v, 4)
        loss = perm(after) - perm(before)
        for i, j in combinations(range(3), 2):
            k = 3 - i - j
            product_gap = (after[i][j] - before[i][j]) * (after[j][i] - before[j][i])
            sq = lambda a, b: after[a][b] * after[b][a]
            require(loss ** 2 >= 4 * product_gap * sq(i, k) * sq(j, k), "two triangle bound")
            require(loss ** 2 >= product_gap * max(sq(i, j), sq(i, k)) * max(sq(i, j), sq(j, k)),
                    "maximum incident overlaps")
            tested += 1
    # If only the rare edge changes, transpositions alone cannot replace
    # the full loss in that last estimate.
    a = phased_path(3, 0)
    b = phased_path(3, Q(1, 4096))
    d = b[0][2]
    require(perm(b) - perm(a) == d * d + 2 * d * Q(1, 64), "marked triangle contact")
    claim("use transposition loss alone in incident bound", d ** 4 >= d ** 2 * Q(1, 64) ** 2, True)
    # A scalar nonconstant row of the arithmetic test, d=l=m=1.
    # For a complex variable pair the trace polynomial is (x^2+y^2)/4.
    # At beta=1/2 the polynomial for each power is half this trace.
    first = Q(2, 3 * 4)
    moment_k = Q(1, 4) * first ** 2
    moment_f = Q(1, 2) * first ** 2
    require(2 * moment_k == Q(1, 72) and 2 * moment_f == Q(1, 36),
            "first half-space row")
    claim("identify the two polynomial substitutions", moment_k, moment_f)
    # Exact finite Gram alignment: W has full row rank and U is an
    # isometric embedding with a rationally rotated two-frame.
    u = [[Q(3, 5), 0], [Q(4, 5), 0], [0, 1]]
    w = [[1, 0, Q(3, 5)], [0, 1, Q(4, 5)]]
    y = mm(u, w)
    require(mm(transpose(u), u) == eye(2), "alignment isometry")
    require(mm(transpose(y), y) == mm(transpose(w), w), "alignment Gram equality")
    require(mm(y, transpose(w)) == mm(u, gram(w)) and det(gram(w)) > 0, "polar recovery")
    wrong = [row[:] for row in y]
    wrong[0][2] = -wrong[0][2]
    claim("preserve column norms but change the shared Gram", mm(transpose(wrong), wrong),
          mm(transpose(w), w))
    STATS["three_states"] = {"sharp_power": "1/5", "marked_tests": tested, "cuts": 3}



def reference_checks():
    # Classical reference recovery for two labels with unequal weights.
    p = [Q(1, 4), Q(3, 4)]
    t = Q(1, 17)
    erasure = [[1 - t, 0, t], [0, 1 - t, t]]
    out = mm([p], erasure)[0]
    posterior = [[Q(p[i] * erasure[i][j], out[j]) for i in range(2)] for j in range(3)]
    require(stochastic(posterior) and mm([out], posterior)[0] == p, "reference recovery")
    delta = plus(mm(erasure, posterior), eye(2), -1)
    require([sum(abs(x) for x in row) for row in delta] == [Q(3 * t, 2), Q(t, 2)],
            "weighted posterior errors")
    claim("every Petz reference attains binary minimax", max(sum(abs(x) for x in row)
          for row in delta), t)
    # Exact powers before and after partial trace in a dominated pair.
    for i in range(2):
        for a, s in ((eye(2)[i], p), (erasure[i], out)):
            upper = sum(Q(x * x, y) for x, y in zip(a, s))
            require(upper <= Q(1, p[i]), "reference domination")
            for v in (Q(1, 8), Q(1), Q(23)):
                value = sum(y * Q(x, x + v * y) ** 2 for x, y in zip(a, s))
                require(v * v * value <= upper, "resolvent tail")
    claim("remove the reference weight from tail", Q(1, p[0]) <= 1, True)
    # The two Mellin estimates balance, with the claimed loss in exponent.
    a, b = Q(1, 8), Q(8)
    cut_fourth = Q(4)
    require(a * cut_fourth == Q(b, cut_fourth ** 2), "tail cutoff")
    require(Q(1, 4) * Q(1, 2) * Q(1, 3) == Q(1, 24), "reference exponent")
    claim("replace tail by a first inverse power at cutoff", a * cut_fourth, Q(b, cut_fourth ** 4))
    # Exact quotients of squared Euler products for the two rotations.
    for s in (Q(0), Q(1, 3), Q(2)):
        r = 1
        for m in range(1, 9):
            z = Q(2 * m - 1, 2)
            r *= Q(z * z, z * z + s * s)
            require(0 < r <= Q(1, 1 + 4 * s * s), "rotation envelope")
            require((r == 1) == (s == 0), "strict finite product")
    claim("rotation normalization stays constant", r, 1)
    # Coherence inside a shared direct summand and between summands.
    rare = Q(1, 23)
    require((rare * Q(3, 5)) ** 2 - (rare * Q(9, 25)) ** 2 == Q(144, 625) * rare ** 2,
            "rare block loss")
    require(Q(8, 5) * rare - Q(32, 25) * rare == Q(8, 25) * rare,
            "rare block contraction")
    # At alpha one third, use vector overlap (3/5)^3 for rational powers.
    amplitude = Q(3, 5) ** 3
    contact = amplitude ** 2
    forward, reverse = Q(3, 5) ** 2, Q(3, 5) ** 4
    require(forward * reverse == contact, "measured pair exponents")
    claim("one non-midpoint overlap equals the root fidelity", forward, amplitude)
    weak = Q(20, 101)
    require(weak ** 4 - weak ** 8 == (weak ** 2 - weak ** 4) * (weak ** 2 + weak ** 4),
            "coherence across summands")
    STATS["reference_channels"] = {"power": "1/24", "tail_tests": 12, "rotation_products": 24}



def fold_checks():
    # Twice the real part of the ternary character.
    coefficients = {}
    for a, b in product(range(3), repeat=2):
        support = (int(a != 0), int(b != 0), int((a + b) % 3 != 0))
        value = 2 if a == b else -1
        coefficients[support] = coefficients.get(support, 0) + value
    require(coefficients == {(0, 0, 0): 2, (1, 1, 0): -2, (1, 0, 1): -2,
                             (0, 1, 1): -2, (1, 1, 1): 4}, "ternary orbit polynomial")
    for j in range(3):
        for values in product(range(2), repeat=2):
            v = list(values)
            v.insert(j, 1)
            derivative = sum(c * mul(v[i] for i in range(3) if e[i])
                             for e, c in coefficients.items() if e[j])
            require(derivative <= 0, "ternary corner derivative")
    # A translation of a square by one step is reversed by the half turn.
    for k in range(2, 8):
        size = 2 ** k
        for v in range(1, size, 2):
            u = (v + size // 2) % size
            require(u % 2 == 1 and (-v + size // 2) % size == (-u) % size,
                    "translation of an orientation class")
    STATS["folding"] = {"ternary_corners": 12, "two_power_orders": 6}


def main():
    recovery_checks()
    sweep()
    split_group_controls()
    higher_actions()
    gaussian_checks()
    p_in, p_out = optical_checks()
    localization_checks()
    reference_checks()
    fold_checks()
    # Append NC-115 here to preserve the numbering of the earlier controls.
    claim("pure-to-pure bunching never decreases without a phase restriction", p_out >= p_in, True)
    require(len(NAMES) == 115 and len(NAMES) == len(set(NAMES)), "control coverage")
    out = {"checks": COUNT, "controls": {"count": len(NAMES), "first": "NC-01",
           "last": "NC-%02d" % len(NAMES)}, "status": "PASS", "theorems": STATS}
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
