"""Pack a bounded family of choices in a word. No uniqueness is required."""
from columns import *


def load_tab(path, source='columns'):
    global h, q, K, Z, O, cap
    load_matrix(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap


def answers(f, j):
    v = V(2041)
    return Bex(v, q, f(j, v))


def entry(f, X, j):
    v = V(2041)
    return Bex(v, q, AND(S.read(X, j, v), f(j, v)))


def table(f, X, d):
    j = V(2040)
    return Ball(j, suc(d), entry(f, X, j))


def info(f, d):
    j = V(2040)
    return Ball(j, suc(d), answers(f, j))


def pack_choices(d, dc, f, supply, keys=None):
    j, v, X, i, U, N, r = vv(2040, 7)
    if keys is not None:
        j, v = keys

    def cell(X, j):
        return Bex(v, q, AND(S.read(X, j, v), f(j, v)))

    def claim(i):
        return Bex(X, K, Ball(j, suc(i), cell(X, j)))

    def emit(X, j, x, lx, read_, val):
        return give(cell(X, j), x, lx, pair(read_, val))

    def base(_):
        def found(lv, p):
            def got(lu, read_):
                eq = D.anti(D.from_succ(j, Z, through(j, Z)), pa(5, j))
                value = emit(U, Z, v, lv, read_, p)
                all_ = S.close([(j, suc(Z))], rw(flip(eq), lambda w: cell(U, w), value))
                return give(claim(Z), U, lu, all_)
            return get(inst(S.initial, v, lv), U, got)
        return get(inst(supply, Z, at(D.zgt, d)), v, found)

    def step(lt, cond, prev):
        ih = lt_le(lt, D.from_succ(d, h, dc))
        k = suc(i)

        def got(lu, prior):
            def got_value(lv, p):
                def wrote(ln, data):
                    last_, copy = split(data)

                    def old(jk):
                        def at_j(lr, rows):
                            read_, val = split(rows)
                            read_new = use(many(copy, (j, jk), (r, lr)), read_)
                            return emit(N, j, r, lr, read_new, val)
                        return get(inst(prior, j, jk), r, at_j)

                    def new(e):
                        return rw(flip(e), lambda w: cell(N, w), emit(N, k, v, lv, last_, p))
                    out = last_case(through(j, k), old, new)
                    return give(claim(k), N, ln, S.close([(j, suc(k))], out))
                return get(many(S.update, (i, ih), (U, lu), (v, lv)), N, wrote)
            return get(inst(supply, k, cond), v, got_value)
        return get(prev, U, got)
    return inst(prefix_induction(i, d, claim, base, step), d, at(D.gt, d))


def tabulate():
    d = V(2047)
    premise = info(R, d)
    return S.close([(d, cap)], pack_choices(d, carg(d)[1], R, hyp(premise)), [premise])


if __name__ == '__main__':
    import sys
    load_tab(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, tabulate())))
