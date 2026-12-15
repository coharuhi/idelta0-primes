"""Generate the block totality and determinism certificates."""
import sys
import write as W
from write import *
from arithmetic import pa, basics, lt_trans, add_lt


def setup():
    global h, B, U, VV, K, a, x, y, d, z, i, j, v, w, q, zero, one, tmp, rank
    zero, one = W.Z, W.O
    h, B, U, VV = [V(l) for l in range(4)]
    K = mul(B, U)
    a, x, y, d, z, i, j, v, w, q = [V(l) for l in range(4, 14)]
    tmp = V(44)
    rank = V(45)
    read.cache_clear()


def slot(n, u, r):
    t = add(mul(B, tmp), r)
    return Bex(tmp, suc(n), AND(-LT(n, mul(u, t)), LT(n, mul(u, suc(t)))))


def address(t, u):
    import ranks
    return ranks.address(t, u)


@cache
def read(n, t, r):
    return Bex(rank, suc(U), AND(address(t, rank), slot(n, rank, r)))


def start():
    return Ball(x, B, Bex(z, K, read(z, zero, x)))


def update():
    # A single write at i+1, preserving all earlier digits.
    l, k = V(17), V(18)
    same = Ball(l, suc(i), Ball(k, B, IF(read(z, l, k), read(q, l, k))))
    return Ball(i, h, Ball(z, K, Ball(y, B, Bex(q, K, AND(read(q, suc(i), y), same)))))


def single():
    return Ball(z, K, Ball(i, suc(h), Ball(x, B, Ball(y, B,
        chain(read(z, i, x), read(z, i, y), EQ(x, y))))))


def instantiate(G, t, r, s):
    return sub(sub(sub(G, a, t), x, r), y, s)


def seed():
    return R(add(mul(a, B), x), y)


def total(G):
    return A(a, Ball(x, B, Bex(y, B, G)))


def unique(G):
    return A(a, Ball(x, B, Ball(y, B, Ball(d, B, chain(G, sub(G, y, d), EQ(y, d))))))


def tag_for(depth):
    return V(14 + depth % 2)


def inner(G, b):
    return instantiate(G, b, v, w)


def edge(G, b, t, n, r):
    number = add(mul(t, h), r)
    p = inner(G, b)
    return Bex(v, B, Bex(w, B, conj(read(n, r, v), read(n, suc(r), w),
        Bex(b, suc(number), AND(EQ(b, number), p)))))


def trace(G, b, t, n, l):
    return Ball(i, l, edge(G, b, t, n, i))


def block(G, b):
    return Bex(z, K, conj(read(z, zero, x), trace(G, b, a, z, h), read(z, h, y)))


def subgoals(G, b):
    def partial(t, n, l):
        return conj(read(n, zero, x), trace(G, b, t, n, l), Bex(y, B, read(n, l, y)))

    def valid(l):
        return Bex(z, K, partial(a, z, l))

    def claim(l):
        return IF(LT(l, suc(h)), valid(l))
    return valid, claim


def be_inside(target, t):
    _, var, body = W.expr[target]
    _, _, neg = W.expr[-body]
    return sub(-neg, var, t)


def intro_exists(goal, args, proof):
    if not args:
        assert goal == proof.f, ('not the right body', show(goal), show(proof.f))
        return proof
    (t, lt), *rest = args
    return give(goal, t, lt, intro_exists(be_inside(goal, t), rest, proof))


def take3(p, r, s, t, fn):
    def last(lr, ls, u):
        d1, d2, e = split(u, 3)
        return get(e, t, lambda lt, bod: fn(lr, ls, d1, d2, *split(bod)))
    return get(p, r, lambda lr, a1: get(a1, s, lambda ls, u: last(lr, ls, u)))


def prove_total(G, b, old):
    r, s, t, e, g, m, n = [V(k) for k in range(20, 27)]
    valid, claim = subgoals(G, b)
    xi = hyp(LT(x, B))

    def begin(lt, first):
        pg = edge(G, b, a, e, i)
        tr = gen(i, intro(LT(i, zero), absurd(hyp(LT(i, zero)), pa(5, i), pg)))
        fin = give(Bex(y, B, read(e, zero, y)), x, xi, first)
        return give(valid(zero), e, lt, pack(first, tr, fin))
    base = intro(LT(zero, suc(h)), get(inst(initial, x, xi), e, begin))
    hnext = hyp(LT(suc(j), suc(h)))
    jh = use(at(pred, j, h), hnext)
    js = lt_trans(jh, at(gt, h))
    ih = use(hyp(claim(j)), js)
    stepno = add(mul(a, h), j)

    def advance(lz, previous):
        first, run, final = split(previous, 3)

        def last_digit(lr, rd):
            def got_output(ls, output):
                upd = inst(inst(inst(write_at, j, jh), e, lz), s, ls)

                def got_code(lw, entry):
                    ds, same = split(entry)

                    def preserve(k, lk, o, lo, po):
                        return use(inst(inst(same, k, lk), o, lo), po)
                    start2 = preserve(zero, at(zgt, j), x, xi, first)

                    def keep_edge(lv, lw0, pv, pw, st):
                        p1 = preserve(i, lt_trans(before, at(gt, j)), m, lv, pv)
                        p2 = preserve(suc(i), add_lt(before, one), n, lw0, pw)
                        goal = edge(G, b, a, g, i)
                        # The old time witness still works. Its bound is re-exposed below.
                        return intro_exists(goal, [(m, lv), (n, lw0)], pack(p1, p2, st))
                    before = hyp(LT(i, j))

                    def copy1(lv, o1):
                        def copy2(lw0, o2):
                            pv, pw, st = split(o2, 3)
                            return keep_edge(lv, lw0, pv, pw, st)
                        return get(o1, n, copy2)
                    left = get(inst(run, i, before), m, copy1)
                    dr = preserve(j, at(gt, j), r, lr, rd)
                    tail = Bex(b, suc(stepno), AND(EQ(b, stepno), instantiate(G, b, r, s)))
                    newstep = give(tail, stepno, at(gt, stepno), pair(refl(stepno), output))
                    last = intro_exists(edge(G, b, a, g, j), [(r, lr), (s, ls)], pack(dr, ds, newstep))
                    right = rw(flip(hyp(EQ(i, j))), lambda index: edge(G, b, a, g, index), last)
                    ilt = hyp(LT(i, suc(j)))
                    newrun = gen(i, intro(ilt.f, cases(use(at(split_last, i, j), ilt), left, right)))
                    end = give(Bex(y, B, read(g, suc(j), y)), s, ls, ds)
                    return give(valid(suc(j)), g, lw, pack(start2, newrun, end))
                return get(upd, g, got_code)
            return get(inst(at(old, stepno), r, lr), s, got_output)
        return get(final, r, last_digit)
    step = intro(hnext.f, get(ih, e, advance))
    all_steps = induction(j, claim(j), base, step)

    def conclude(lz, args):
        fst, tr, fin = split(args, 3)

        def end(ly, p):
            target = Bex(y, B, block(G, b))
            return intro_exists(target, [(s, ly), (e, lz)], pack(fst, tr, p))
        return get(fin, s, end)
    ans = get(use(at(all_steps, h), at(gt, h)), e, conclude)
    return gens([a, x], intro(xi.f, ans))


def close_uniqueness(x, px, y, py, d, pd, p):
    return gen(x, intro(px.f, gen(y, intro(py.f, gen(d, intro(pd.f, p))))))
