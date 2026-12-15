"""Turn a canonically missed word into a missed binary entry of a square array."""
from common import *
from addresses import radix_single
from bitdiff import same, bit
from field import vv
import reuse, smooth as S, ranks as A, addresses as T
import sys


def nested(pairs, body):
    for x, b in reversed(pairs):
        body = Bex(x, b, body)
    return body


def init(path):
    S.init(path)
    prepare()


def prepare():
    global h, rad, m, B, L0, span, pars, frame, cover, single, total, unique, avoids, diff, pos
    global msg_core, graph_core
    h, rad, m = vv(3850, 3)
    B, L0 = vv(400, 2)
    T.h, T.B, T.m, T.U = h, rad, m, L0
    A.B, A.m, A.Z, A.O = rad, m, W.Z, W.O
    span = mul(rad, suc(h))
    pars = [h, rad, L0, m, B]
    frame = [LT(h, m), EQ(rad, suc(m)), S.dy(rad), A.address(h, L0), LT(W.O, B), LE(B, L0)]
    lt, base, dy, addr, big, low = map(hyp, frame)
    dy_end = proj(proj(addr, 0), 0)
    pos = L(pa(9, rad), D.mul_l(proj(dy, 0), at(D.zgt, h)))
    cover, single = split(apply(at(reuse.copy('addresses'), h, rad, L0, m), lt, base, dy, addr))
    diff = use(at(reuse.copy('bitdiff'), L0), dy_end)
    prior = apply(at(reuse.copy('canonical'), B, L0), big, low, dy_end)
    total, _, _, unique, avoids = split(prior, 5)
    # Recover the two actual formula templates from the avoidance conclusion.
    def inner(f):
        _, _, j = W.expr[abs(f)]
        rhs = W.expr[-j][2]
        return -rhs if f > 0 else rhs
    kbody = inner(inner(avoids.f))
    wbody = inner(-W.expr[-kbody][2])
    _, neg_msg, graph_core = W.expr[-wbody]
    msg_core = -neg_msg


def msg(k, w):
    return W.sub(W.sub(msg_core, V(490), k), V(494), w)


def graph(p, k, w):
    return W.sub(W.sub(W.sub(graph_core, V(406), p), V(490), k), V(494), w)


def offset(x, y):
    return add(mul(span, x), y)


def bounds(k, t, x, y, w):
    return [(k, suc(L0)), (t, suc(L0)), (x, span), (y, span), (w, B)]


def tagged(k, t, x, y):
    return [S.dy(k), S.dy(t), T.tag(k, x), T.tag(t, y)]


def data(n):
    k, t, x, y, w = vv(3860, 5)
    return nested(bounds(k, t, x, y, w), conj(*tagged(k, t, x, y), EQ(n, offset(x, y)), msg(k, w), bit(t, w)))


def bad(p):
    k, t, x, y, z = vv(3871, 5)
    return nested(bounds(k, t, x, y, z), conj(*tagged(k, t, x, y), graph(p, k, z),
                                      -same(data(offset(x, y)), bit(t, z))))


def agreement(k, t, x, y, w, lk, lt, lx, ly, lw, dk, dt, tx, ty, value):
    n = offset(x, y)
    f = data(n)
    a, b, u, v, r = vv(3880, 5)

    def inspect(la, lb, lu, lv, lr, body):
        _, _, ta, tb, en, other, br = split(body, 7)
        xu, yv = radix_single(span, pos, n, x, y, u, v, ly, lv, refl(n), en)
        ak = apply(at(single, a, k, x), rw(flip(xu), lambda l: T.tag(a, l), ta), tx)
        bt = apply(at(single, b, t, y), rw(flip(yv), lambda l: T.tag(b, l), tb), ty)
        value2 = rw(ak, lambda l: msg(l, r), other)
        unq = use(inst(unique, k, lk), dk)
        eq = apply(inst(inst(unq, r, lr), w, lw), value2, value)
        return rw(eq, lambda z: bit(t, z), rw(bt, lambda l: bit(l, r), br))
    first = intro(f, wrap_ex(hyp(f), [a, b, u, v, r], inspect))
    body = pack(dk, dt, tx, ty, refl(n), value, hyp(bit(t, w)))
    wit = intro_exists(f, list(zip([k, t, x, y, w], [lk, lt, lx, ly, lw])), body)
    return first, intro(bit(t, w), wit)


def prove():
    p, k, t, x, y, z, w = vv(3870, 7)
    lp = hyp(LT(p, B))

    def slot(lk, body):
        dk, witness = split(body)

        def values(lw, value, lz, candidate):
            actual, exclusion = split(value)
            ne = prove_by_contra(EQ(w, z), rw(flip(hyp(EQ(w, z))), lambda r: graph(p, k, r), candidate), exclusion)

            def limit(i, l):
                return lt_le(l, hyp(frame[-1]))
            lost = use(inst(inst(diff, w, limit(w, lw)), z, limit(z, lz)), ne)

            def digit(lt, different):
                dt, disagree = split(different)

                def avail(u, l, d):
                    return use(inst(cover, u, l), d)

                def labels(lx, tx, ly, ty):
                    fwd, back = agreement(k, t, x, y, w, lk, lt, lx, ly, lw, dk, dt, tx, ty, actual)
                    assumption = hyp(same(data(offset(x, y)), bit(t, z)))
                    left_ = intro(bit(t, w), use(proj(assumption, 0), use(back, hyp(bit(t, w)))))
                    right_ = intro(bit(t, z), use(fwd, use(proj(assumption, 1), hyp(bit(t, z)))))
                    conflict = prove_by_contra(assumption.f, pair(left_, right_), disagree)
                    answer = pack(dk, dt, tx, ty, candidate, conflict)
                    return intro_exists(bad(p), list(zip([k, t, x, y, z], [lk, lt, lx, ly, lz])), answer)
                return get(avail(k, lk, dk), x, lambda *a: get(avail(t, lt, dt), y, lambda *b: labels(*a, *b)))
            return get(lost, t, digit)
        at_k = use(inst(inst(total, p, lp), k, lk), dk)
        return get(witness, w, lambda *a: get(at_k, z, lambda *b: values(*a, *b)))
    result = get(inst(avoids, p, lp), k, slot)
    return gens(pars, intros(frame, intro_all([(p, B)], result)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
