"""Bit geometry on a binary cube. The code only writes sequents."""
from polybase import *
from interleave import place as coord, lane
from state_digit import residue
from machine import num, rep, setup_normal, mult, slot, symbol, band, every, many, slots0, branch, mask_options, channel, reduced_sum, rem
from polymodule import read_goal
from catalog import modules, prior
from pathlib import Path
import functools
from leading import lead


def assumptions(name):
    return modules.get(name, prior.get(name, []))


@cache
def statement(name):
    f = read_goal(name)
    for earlier in assumptions(name):
        goal = statement(earlier)
        assert f > 0 and W.expr[f][:2] == ('|', -goal), (name, earlier, W.show(f, 3))
        f = W.expr[f][2]
    return f


def certify(body):
    name = Path(sys.argv[1]).stem

    def run():
        inputs = assumptions(name)
        data = [hyp(statement(k)) for k in inputs]
        return intros([p.f for p in data], body(*data))
    main(run)


def assemble(name):
    """Import the dependency graph once, discharging every module with cuts."""
    proved = {}

    def close(k):
        if k not in proved:
            facts = [close(i) for i in assumptions(k)]
            source = previous(k + '_shared' if k in ('binaryring', 'machine', 'probes') else k)
            p = apply(source, *facts) if facts else source
            assert not p.ctx and p.f == statement(k)
            proved[k] = p
            print(k, W.total_lines, flush=True)
        return proved[k]
    return close(name)


def cube_band(x):
    return mul(mul(num(16), num(16)), suc(x))


def moved(i, steps):
    for _ in range(steps):
        i = twice(i)
    return i


def direction(k):
    return bool(k % 2)


def distance(k):
    return 2 if k < 10 else 1


def dest(k, i):
    return coord(moved(i, distance(k)), direction(k))


def src(k, i):
    return coord(i, not direction(k))


def flip_index(k):
    return coord(W.O if k < 14 else twice(W.O), direction(k))


def mask(k, j, z):
    if k == 0:
        return LT(W.O, W.Z)
    if k >= 12:
        return EQ(j, flip_index(k))
    i = V(1910)
    return Bex(i, suc(j), conj(dy(i), EQ(dest(k, i), j), bit(src(k, i), z)))


def edge(k, M, x, y):
    return graph(M, lambda j: mask(k, j, x), x, y)
moves = [0, *range(8, 16)]


def by_move(data, k):
    return split(data, len(moves))[moves.index(k)]


def side(pair0, odd):
    return proj(pair0, int(odd))


def increase(i, di, n):
    for _ in range(n):
        di = dbl(i, di)
        i = twice(i)
    return di


def side_dy(prod, i, di, odd):
    q = mult(prod, di, di)
    return dbl(mul(i, i), q) if odd else q


def below_coord(i, di, odd):
    b = D.factor(proj(di, 0), i)
    return le_le(b, D.in_sum(mul(i, i), mul(i, i))) if odd else b


def side_laws(laws, i, j, di, dj, odd):
    return split(split(law(laws, i, j, di, dj), 3)[int(odd)], 3)


def window(z):
    return mul(num(32), suc(z))


def never():
    return pa(5, W.O)


def exact(k, z, t):
    j = V(1934)
    return W.A(j, IF(dy(j), iff(bit(j, t), xor(bit(j, z), mask(k, j, z)))))


def product_positive(a, b):
    return L(pa(9, D.data(a)[1]), D.mul_l(a, b))


def distinct_bits(goal, atoms, *proofs):
    return boole(goal, list(dict.fromkeys(atoms)), *proofs)


def wide_lane(z, x, odd):
    i = V(1944)
    return W.A(i, IF(dy(i), iff(bit(i, x), bit(coord(i, odd), z))))


def shifted_bit(i, x, n):
    j = V(1945)
    return Bex(j, suc(i), conj(dy(j), EQ(moved(j, n), i), bit(j, x)))


def amount(k, y):
    return moved(y, distance(k)) if k < 12 else W.O if k < 14 else twice(W.O)


def active_at(k, odd):
    return k != 0 and direction(k) == odd


def lane_step(k, x, y, u, odd):
    return polyadd(x, amount(k, y), u) if active_at(k, odd) else EQ(u, x)


def linked(f, m, x, y):
    i = V(1962)
    return Bex(i, m, AND(rem(f, x, i), rem(f, y, i)))


def category(l, k):
    return conj(*[EQ(l, num(i)) if i == k else -EQ(l, num(i)) for i in moves[1:]])


def action(M, l, x, y):
    return conj(*(IF(category(l, k), edge(k, M, x, y)) for k in moves))


def impose(positive, h, p, alt):
    missing = intro(-h.f, absurd(h, hyp(-h.f), alt))
    given = intro(h.f, p)
    return pair(given, missing) if positive else pair(missing, given)


def numeral_ne(i, j):
    if i > j:
        v = hyp(EQ(num(i), num(j)))
        return prove_by_contra(v.f, flip(v), numeral_ne(j, i))
    assert i < j
    ge = setup_normal()[2](num(i), num(j - 1), pa(5, num(j - 1 - i)))
    return neq(under(ge))


def numeric_case(i):
    return pack(*(refl(num(i)) if i == j else numeral_ne(i, j) for j in moves[1:]))


def classify(l, fn):
    def step(k, past):
        if k == 16:
            return fn(0, pack(*past))

        def yes(hit):
            raw = rw(flip(hit), lambda v: category(v, k), numeric_case(k))
            return fn(k, raw)
        return by_cases(EQ(l, num(k)), yes, lambda h: step(k + 1, [*past, h]))
    return step(8, [])


def exact_letter(l, z, t):
    return conj(*(IF(category(l, k), exact(k, z, t)) for k in moves))


def dispatch(l, k, known, proof, F):
    def item(i):
        if k == i:
            return intro(category(l, i), proof)
        idx = (i or k) - 8
        other = hyp(category(l, i))
        missing = absurd(split(known, 8)[idx], split(other, 8)[idx], F(i))
        return intro(other.f, missing)
    return pack(*(item(i) for i in moves))
