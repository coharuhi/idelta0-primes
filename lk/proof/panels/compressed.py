"""One index below the actual interval length records the flagged bits."""
from bitappend import *
import sums
import positions as S, inst as expand
from definitions import Least


def init(path):
    global Z, O, h, B, U, m, K, n, Q, J, i, s, w, d, frame, parameters, chosen
    S.init(path)
    sums.Z, sums.O = W.Z, W.O
    Z, O, K = W.Z, W.O, S.K
    h, B, U, m, n, Q, J, i, s, w, d = S.parameters
    frame = S.frame[:6] + [LT(d, B), S.exact(d)]
    parameters = [h, B, U, m, n, Q, J, i, s, d]
    chosen = Least(lambda word: S.body(word, d))


def inputbit(z, j):
    return R(sums.address(1, [z, j]), W.Z)


def atslot(t, j, r):
    return AND(S.flag(j), read(t, j, r))


def code(z, c):
    t, j, r = vv(2490, 3)
    rules = Ball(j, J, Ball(r, B, IF(atslot(t, j, r), iff(bit(r, c), inputbit(z, j)))))
    return Bex(t, K, AND(chosen.at(t), rules))


def tagged(z, v):
    a = V(2493)
    return Bex(a, J, AND(atslot(w, a, v), inputbit(z, a)))


def prove():
    z, u, c, j, r, a, b, t, f, v = vv(2494, 10)
    *_, jh, ls, ld, raw = map(hyp, frame)
    selected = chosen.choose(K, raw, w)
    pos = at(reuse.copy('positions'), *S.parameters)

    def replace(x, y):
        if y != Z:
            return R(x, y)
        return tagged(z, x)
    total = at(expand.copy('cube', replace), d)

    def build(lw, good):
        j, r = vv(2491, 2)
        dy, all_, sep = split(apply(pos, *map(hyp, frame[:6]), lw, ld, proj(good, 0)), 3)
        dest = Bex(c, d, code(z, c))

        def witness(lc, prescribed):
            lj = hyp(LT(j, J))
            lr = hyp(LT(r, B))
            slot = hyp(atslot(w, j, r))
            dr, small = split(use(many(all_, (j, lj), (r, lr)), slot))
            reaches = use(inst(prescribed, r, small), dr)

            def got(la, record):
                sa, bz = split(record)
                eq = apply(many(sep, (j, lj), (a, la), (r, lr)), slot, sa)
                return rw(flip(eq), lambda p: inputbit(z, p), bz)
            first = get(hyp(tagged(z, r)), a, got)
            second = give(tagged(z, r), j, lj, pair(slot, hyp(inputbit(z, j))))
            agree = combine_iff(reaches, equiv(tagged(z, r), inputbit(z, j), first, second))
            spec = intro_all([(j, J), (r, B)], intro(slot.f, agree))
            out = give(code(z, c), w, lw, pair(good, spec))
            return give(dest, c, lc, out)
        return get(proj(use(total, dy), 0), c, witness)
    exists = gen(z, get(selected, w, build))
    # One common index forces agreement at every flagged column.
    tag = hyp(S.flag(j))
    lj = hyp(LT(j, J))

    def take(lt, part, lf, other):
        p, left = split(part)
        q, right = split(other)
        same = chosen.single(t, f, p, q)

        def for_digit(lv, rd):
            st = pair(tag, rd)
            sf = rw(same, lambda a0: atslot(a0, j, v), st)
            A0 = use(many(left, (j, lj), (v, lv)), st)
            B0 = use(many(right, (j, lj), (v, lv)), sf)
            return combine_iff(reflect(A0), B0)
        return get(many(T.total, (t, lt), (j, lt_trans(lt_le(lj, jh), at(D.gt, h)))), v, for_digit)

    def extract(lt, part):
        return get(hyp(code(u, c)), f, lambda lf, other: take(lt, part, lf, other))
    agree = get(hyp(code(z, c)), t, extract)
    force = gens([z, u, c], intros([code(z, c), code(u, c)], intro_all([(j, J)], intro(tag.f, agree))))
    return gens(parameters, intros(frame, pair(exists, force)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
