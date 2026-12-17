"""Check the primitive register program one basic block at a time.

A register holds either a formula/term or a proved sequent. The previous
interval formula is a syntax parameter. No new identity or equality leaf
is allowed for it. The program itself transports those sequents.
"""
import json
from pathlib import Path
from functools import cache
from wide_depth import WIDE_DEPTH
import check as C
from check import (make, lt, eq, plus, mul, zero, one, IF, AND, OR, ALL,
                   nodes, free, bounded, variable, term, form, remove, need)

V = lambda i: make('v', i)
h, B, U, b, N, K = map(V, [480, 500, 481, 482, 537, 534])
gvars = [h, B, U, b]


def bits(*xs):
    mask = 0
    for x in xs:
        mask |= free[abs(x)]
    return mask

# Numerical registers contain products of h, or a product times K.
# The placeholder itself may never be used as a variable.
L, A = map(V, [4000, 4001])
free[L] = free[h]
free[A] = free[h] | free[K]


def real_var(i):
    return variable(i) and i not in (L, A)


def previous(key, parity):
    @cache
    def graph(s, t, v):
        need(all(map(term, [s, t, v])))
        # In a previous graph the start is below just the six outer
        # binders. The cutoff is passed down the whole chain. The value
        # occurs in the final digit test under the code, place and quotient.
        for phase in ([0, 1] if parity is None else [parity]):
            outer = 3100 + 6 * (1 - phase)
            need(not free[s] & bits(*map(V, range(outer, outer + 6))))
            need(not free[v] & bits(*map(V, [outer, 45, 44])))
        need(not free[t] & bits(*map(V, range(3100, 3112))))
        i = len(nodes)
        nodes.append(('parameter', graph, s, t, v))
        free.append(bits(*gvars, s, t, v))
        bounded.append(True)
        return i

    return graph


@cache
def subst(f, x, t):
    if x == t or not free[x] & free[abs(f)]:
        return f
    if f < 0:
        return -subst(-f, x, t)
    if f == x:
        return t
    op, *args = nodes[f]
    # The computation must leave the fixed parameters of an earlier
    # formula and the formal product terms alone.
    need(f not in (L, A))
    if op == 'parameter':
        g, *ts = args
        need(x not in gvars)
        return g(*(subst(i, x, t) for i in ts))
    a, b0 = args
    if op == 'E':
        need(not free[a] & free[t])
        return make(op, a, subst(b0, x, t))
    return make(op, subst(a, x, t), subst(b0, x, t))


def suc(x):
    return plus(x, one)


def some(x, n, f):
    return make('E', x, AND(lt(x, n), f))


def every(x, n, f):
    return ALL(x, IF(lt(x, n), f))


def weight(i, r):
    return make('R', i, r)


def conj(*xs):
    *rest, g = xs
    for x in reversed(rest):
        g = AND(x, g)
    return g


def dyadic(z):
    x, y, k = map(V, (240, 241, 242))
    even = some(k, suc(x), eq(plus(k, k), x))
    return AND(lt(zero, z), every(x, suc(z), every(y, suc(z),
        IF(eq(mul(x, y), z), IF(lt(one, x), even)))))


def rank(j, z):
    w, i = map(V, (280, 281))
    return AND(dyadic(z), some(w, suc(z), AND(eq(plus(z, w), plus(one, mul(B, w))),
                                    some(i, suc(z), eq(w, plus(mul(b, i), j))))))


def read(c, j, v):
    z, a, q = map(V, (45, 283, 44))
    digit = plus(mul(B, q), v)
    place = AND(rank(j, z), every(a, z, -rank(j, a)))
    bounds = AND(-lt(c, mul(z, digit)), lt(c, mul(z, suc(digit))))
    return some(z, suc(U), AND(place, some(q, suc(c), bounds)))


def seed(s, t, v):
    return AND(IF(lt(s, t), weight(s, v)), OR(lt(s, t), eq(v, zero)))


def growth(g, phase):
    @cache
    def result(s, t, v):
        base = 3100 + 6 * phase
        c, j, x, y, u, a = map(V, range(base, base + 6))
        offset = plus(s, mul(j, L))
        child = some(a, suc(offset), AND(eq(a, offset), g(a, t, u)))
        add = every(u, B, IF(child, eq(y, plus(x, u))))
        rows = every(j, h, some(x, B, some(y, B, conj(read(c, j, x), read(c, suc(j), y), add))))
        tape = some(c, mul(B, U), conj(read(c, zero, zero), rows, read(c, h, v)))
        ok = lt(h, suc(h))
        return AND(IF(ok, tape), OR(ok, eq(v, zero)))

    return result


def facts(g, t, cap):
    v, x, y = map(V, (1560, 1570, 1571))
    return [ALL(t, some(v, B, g(t, v))),
            ALL(t, every(x, B, IF(g(t, x), -lt(cap, x)))),
            ALL(t, every(x, B, every(y, B, IF(g(t, x), IF(g(t, y), eq(x, y))))))]


def gamma():
    z = V(282)
    return [lt(h, b), eq(B, suc(b)), dyadic(B), some(z, suc(U), rank(h, z)), lt(one, B),
            *facts(weight, V(1550), K), lt(zero, h)]


def invariant(g, length, cap):
    u = V(1550)
    first = [ALL(u, f) for f in facts(lambda t, v: g(u, t, v), V(1551), cap)]
    s, t, p, q, r = map(V, (530, 531, 2600, 2601, 2602))
    start = ALL(s, every(p, B, IF(g(s, zero, p), eq(p, zero))))
    outside = OR(lt(t, s), -lt(t, plus(s, length)))
    delta = AND(OR(outside, eq(p, plus(q, r))), IF(outside, eq(p, q)))
    step = ALL(s, ALL(t, every(p, B, IF(g(s, suc(t), p), every(q, B,
         IF(g(s, t, q), every(r, B, IF(weight(t, r), delta))))))))
    return IF(lt(cap, B), conj(*first, start, step))


def conclusion(g, aliases, power):
    e = V(3820)

    def clipped(t, v):
        active = lt(e, suc(N))
        formula = some(e, suc(t), conj(eq(e, t), IF(active, g(zero, e, v)), OR(active, eq(v, zero))))
        aliases[formula] = (h, B, U, b, N, t, v)
        return formula

    t, p, q, l = map(V, (531, 2600, 2601, 2602))
    init = every(p, B, IF(clipped(zero, p), eq(p, zero)))
    step = every(t, N, every(p, B, IF(clipped(suc(t), p), every(q, B,
         IF(clipped(t, q), every(l, B, IF(weight(t, l), eq(p, plus(q, l)))))))))
    result = conj(*facts(clipped, V(1550), mul(N, K)), init, step)
    for f in reversed([*gamma(), lt(mul(power, K), B), -lt(power, N)]):
        result = IF(f, result)
    for x in (K, N, b, U, B, h):
        result = ALL(x, result)
    return result


def sequent(f):
    return tuple(sorted([*(-x for x in gamma()), f]))


def interface(data):
    def decode(t):
        op, *xs = t
        need(op in ('v', '0', '1', '+', '*'))
        if op == 'v':
            need(len(xs) == 1 and type(xs[0]) == int and 0 <= xs[0] < 4000)
            return V(*xs)
        return make(op, *map(decode, xs))

    out = []
    for op, sign, *terms in data:
        need(type(sign) == int and sign in (-1, 1) and op in ('syntax', 'id', 'eq'))
        need(len(terms) == (6 if op == 'eq' else 3))
        out.append((op, sign, *map(decode, terms)))
    return out


def apply(g, row):
    op, sign, *params, s, t, v = row
    f = sign * g(s, t, v)
    if op == 'syntax':
        return f
    if op == 'id':
        return tuple(sorted([f, -f]))
    x, l, r = params
    need(real_var(x))
    return tuple(sorted([-eq(l, r), -subst(f, x, l), subst(f, x, r)]))


def run(op, a, get):
    def X(i):
        j = get(i)
        need(type(j) == int)
        return j

    def F(i):
        j = X(i)
        need(form(j))
        return j

    def S(i):
        seq = get(i)
        need(isinstance(seq, tuple))
        return seq

    if op in ('0', '1', 'v', '+', '*', '=', '<', 'R', 'E', '|'):
        if op == 'v':
            need(len(a) == 1 and 0 <= a[0] < 4000)
            return V(a[0])
        if op == 'E':
            need(real_var(X(a[0])))
        return make(op, *map(X, a))
    if op == 'id':
        i, = a
        f = F(i)
        need(nodes[abs(f)][0] in ('=', '<', 'R'))
        seq = (f, -f)
    elif op == 'refl':
        i, = a
        seq = (eq(X(i), X(i)),)
    elif op == 'eq':
        x, s, t, f = map(X, a)
        need(real_var(x) and term(s) and term(t))
        need(nodes[abs(f)][0] in ('=', '<', 'R'))
        seq = (-eq(s, t), -subst(f, x, s), subst(f, x, t))
    elif op == 'pa':
        i, x, y, z = a
        if i == 4:
            need(real_var(X(z)))
        seq = (C.arithmetic(i, X(x), X(y), X(z)),)
    elif op == 'ind':
        x, f = map(X, a)
        need(real_var(x) and form(f) and bounded[abs(f)])
        step = ALL(x, IF(f, subst(f, x, plus(x, one))))
        seq = (IF(subst(f, x, zero), IF(step, ALL(x, f))),)
    elif op == 'w':
        p, i = a
        seq = S(p) + (F(i),)
    elif op == 'c':
        p, i = a
        seq = remove(S(p), F(i))
        need(F(i) in seq)
    elif op == 'cut':
        p, q, i = a
        seq = remove(S(p), F(i)) + remove(S(q), -F(i))
    elif op == 'or':
        p, i, j = a
        seq = remove(remove(S(p), F(i)), F(j)) + (OR(F(i), F(j)),)
    elif op == 'and':
        p, q, i, j = a
        ctx = remove(S(p), F(i))
        need(ctx == remove(S(q), F(j)))
        seq = ctx + (AND(F(i), F(j)),)
    elif op in ('all', 'ex'):
        p, i, j, k = a
        x, f, t = X(i), F(j), X(k)
        need(real_var(x) and term(t))
        ctx = remove(S(p), subst(f, x, t))
        if op == 'all':
            g = ALL(x, f)
            need(real_var(t) and all(free[abs(v)] & free[t] == 0 for v in ctx + (g,)))
        else:
            g = make('E', x, f)
        seq = ctx + (g,)
    else:
        raise ValueError("unknown rule")
    return tuple(sorted(seq))


def wrapper_size():
    """Read the paired-derivation cost from the checked graph constructors.

    Count predicate occurrences separately, since each is replaced with
    one invocation of the paired program for the supplied weight.
    """
    @cache
    def charge(f):
        tag, x, y = nodes[abs(f)]
        if tag == 'E':
            n, k = charge(y)
            return n + 2, k
        if tag == '|':
            a, p = charge(x)
            b, q = charge(y)
            return a + b + 5, p + q
        need(tag in ('=', '<', 'R'))
        return (0, 1) if tag == 'R' else (1, 0)

    def price(g):
        outputs = {}
        conclusion(g, outputs, h)
        costs = {charge(k) for k in outputs}
        (count, multiplicity), = costs
        need(multiplicity == 1)
        return count

    base = price(seed)
    step = price(growth(seed, 0))
    need(price(growth(seed, 1)) == step)
    return base, step - base


def verify(path, terms):
    costs = {}

    def measured(tag, position, op, args, get):
        # The literal writer expands the predicate leaves in the common
        # prefix. A later block must obtain such a sequent by reference.
        need(tag == 'common' or op not in ('R', 'v'))
        result = run(op, args, get)
        if isinstance(result, tuple):
            replacement = op in ('id', 'eq') and nodes[abs(get(args[-1]))][0] == 'R'
            need(not replacement or tag == 'common')
            row = (int(not replacement), int(replacement), int(op == 'ind'))
            need(costs.setdefault((tag, position), row) == row)
        return result

    def total_cost(depth):
        n = 1 << depth
        uses = dict(common=1, seed=1, even=n // 2, odd=n // 2, pair=n-1, end=1)
        base, layer = wrapper_size()
        totals = [sum(uses[tag] * row[j] for (tag, _), row in costs.items()) for j in range(3)]
        return *totals, base + n * layer

    with path.open() as src:
        m, k = map(int, next(src).split())
        need(m == len(terms) and 0 < k < 100000)
        common = [None]

        def resolve(i, local):
            need(0 < abs(i) < (1 << 30))
            obj = local[abs(i) - 100000] if abs(i) > 100000 else common[abs(i)]
            if i < 0:
                need(type(obj) == int and form(obj))
                return -obj
            return obj

        def row():
            op, *args = next(src).split()
            return op, list(map(int, args))

        for _ in range(k):
            op, args = row()
            common.append(measured('common', len(common), op, args, lambda i: resolve(i, [])))
        blocks = {}
        for tag in ('seed', 'even', 'odd', 'pair', 'end'):
            name, length = next(src).split()
            need(name == tag and 0 <= int(length) < 100000)
            code = [row() for _ in range(int(length))]
            outputs = list(map(int, next(src).split()))
            need(len(outputs) == m + 2)
            if tag == 'seed':
                need(not code)
            if tag == 'pair':
                # Address lookup at a join uses a local proof reference.
                need(100000 < outputs[0] <= 100000 + len(code))
                need(code[outputs[0] - 100001][0] not in ('input', 'take', 'arg'))
            blocks[tag] = (code, outputs)
        need(next(src, None) is None)
        # The two parities can read the ports in different orders. They
        # must have equal sizes for syntax, sequents and induction counts.
        def operations(tag):
            return sorted(op for op, _ in blocks[tag][0])

        need(operations('even') == operations('odd'))

    def invoke(tag, ports, scalars, inputs, expected, result=None):
        code, outputs = blocks[tag]
        local = [None]

        def get(i):
            return resolve(i, local)

        for i, (op, args) in enumerate(code, 1):
            try:
                if op == 'take':
                    k, j = args
                    need(0 <= j < m and 1 <= k <= len(ports))
                    g, allowed = ports[k - 1]
                    need(j in allowed)
                    value = apply(g, terms[j])
                elif op == 'arg':
                    index, = args
                    value = scalars[index]
                elif op == 'input':
                    index, = args
                    need(1 <= index <= len(inputs))
                    value = inputs[index - 1]
                else:
                    value = measured(tag, i, op, args, get)
            except Exception as exc:
                raise ValueError(f'{tag} operation {i} {op} {args}') from exc
            local.append(value)
        top, goal, *out = outputs
        need(get(top) == expected and get(goal) in expected)
        available = set()
        for j, ref in enumerate(out):
            if ref:
                need(result is not None and get(ref) == apply(result, terms[j]))
                available.add(j)
        return get(top), available

    def exports(tag):
        return {j for j, x in enumerate(blocks[tag][1][2:]) if x}

    def transition(a, z, length, cap, factor):
        source = invariant(a, length, cap)
        target = invariant(z, mul(factor, length), mul(factor, cap))
        return sequent(IF(source, target))

    # First check all promises about the two alternating banks. A read
    # after either an even or an odd number of leaves must be defined.
    start = sequent(invariant(seed, one, K))
    initial, first = invoke('seed', [], {}, [], start, seed)
    banks = [first & exports('odd'), exports('even')]
    for phase, tag in enumerate(('even', 'odd')):
        old = previous(1, phase)
        new = growth(old, phase)
        expected = transition(old, new, L, A, h)
        _, available = invoke(tag, [(old, banks[phase])], {0: L, 1: A}, [], expected, new)
        need(banks[1 - phase] <= available)
        print(tag, len(blocks[tag][0]), 'instructions,', len(available), 'output registers')
    both = banks[0] & banks[1]
    # Each width uses two copies of the preceding implication. Check the
    # actual product term and every primitive instruction at every join.
    factors = [h]
    for _ in range(WIDE_DEPTH):
        a, b0, c = [previous(i, None) for i in range(3)]
        p = factors[-1]
        left = transition(a, b0, L, A, p)
        right = transition(b0, c, mul(p, L), mul(p, A), p)
        square = mul(p, p)
        invoke('pair', [(g, both) for g in (a, b0, c)], {0: L, 1: A, 2: p},
               [left, right], transition(a, c, L, A, square))
        factors.append(square)
    checked = {}
    for depth in (17, WIDE_DEPTH):
        p = factors[depth]
        last = previous(1, 0)
        aliases = {}
        expected = (conclusion(last, aliases, p),)
        inputs = [initial, transition(seed, last, one, K, p)]
        proved, _ = invoke('end', [(seed, first), (last, banks[0])], {2: p}, inputs, expected)
        checked[depth] = proved[0], aliases, total_cost(depth)
    print('OK  seed, both growth blocks,', WIDE_DEPTH, 'compositions and both conclusions')
    return checked


if __name__ == '__main__':
    verify(Path('steps.txt'), interface(json.loads(Path('ports.json').read_text())))
