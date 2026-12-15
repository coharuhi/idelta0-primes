"""One bounded induction over the alphabet cutoff. Copies both field proofs."""
from field import *
import reuse


def path(B):
    return Ball(V(761), B, rule(V(761)))


def result(s):
    return IF(mark(s), good(s))


def claim(B):
    return IF(path(B), Ball(V(761), B, result(V(761))))


def prove():
    bottom = reuse.copy('base')
    rise = reuse.copy('extension')
    B, s = V(760), V(761)
    q, c, d = vv(780, 3)
    small = hyp(LT(s, W.Z))
    start = intro(path(W.Z), intro_all([(s, W.Z)], absurd(small, pa(5, s), result(s))))
    rules = hyp(path(suc(B)))
    lower = intro_all([(s, B)], inst(rules, s, lt_trans(hyp(LT(s, B)), at(D.gt, B))))
    earlier = use(hyp(claim(B)), lower)
    m = hyp(mark(B))
    node = use(inst(rules, B, at(D.gt, B)), m)
    _, f, g = W.expr[node.f]
    same, table_ = split(hyp(f))
    base = rw(flip(same), good, use(bottom, table_))

    def extend(lq, lc, info):
        sq, mark_, half, local_ = split(info, 4)
        laws, old = split(use(inst(earlier, q, lq), mark_))

        def get_half(_, e):
            twice_d, missing = split(e)
            same = doubled_eq(d, c, trans(twice_d, flip(half)))
            previous = rw(same, lambda t: miss(q, t), missing)
            up = apply(at(rise, q, c), lc, half, local_, laws, previous)
            return rw(flip(sq), good, up)
        return get(old, d, get_half)
    top = intro(m.f, cases(node, base, wrap_ex(hyp(g), [q, c], extend)))
    le = D.from_succ(s, B, hyp(LT(s, suc(B))))
    final = D.with_le(le, lambda lt: inst(earlier, s, lt), lambda e: rw(flip(e), result, top))
    step = intro(rules.f, intro_all([(s, suc(B))], final))
    return induction(B, claim(B), start, step)


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
