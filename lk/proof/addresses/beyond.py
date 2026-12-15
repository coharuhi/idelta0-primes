"""A point predictor with global advantage forces an unrepresented
word decoder. The decoder uses just one triple of small advice values."""
from advice import *
import missed as M, parity as Y0, routing as T
from bitdiff import bit, same


def setup0(path):
    global params, c, z, label, k, t, x, y, p, u, var, formula, cap
    start(path)
    params = parameters()
    c, z, label = map(V, [556, 557, 3824])
    k, t, x, y, p, u, var = vs(3870, 7)
    formula = dec(var, c, z, label)
    # From here, rank and address notation refers to the slots of the
    # missed message. Keep the decoding formula frozen as syntax.
    M.prepare()
    cap = hyp(LE(mul(M.span, M.span), C.a.Y))


def decode(n):
    return W.sub(formula, var, n)


def raw(p, k, u):
    return R(add(mul(k, M.B), p), u)


def allbits(k, v):
    dk, dt, tx, ty = M.tagged(k, t, x, y)
    equal = same(decode(M.offset(x, y)), bit(t, v))
    return Ball(t, suc(M.L0), IF(dt, Ball(x, M.span, Ball(y, M.span, chain(tx, ty, equal)))))


def represented(p):
    fit = same(raw(p, k, u), allbits(k, u))
    return Ball(k, suc(M.L0), IF(smooth.dy(k), Ball(u, M.B, fit)))


def claim():
    return Ball(p, M.B, -represented(p))


def no_row(recovered):
    lp = hyp(LT(p, M.B))
    good = hyp(represented(p))
    w = V(3877)
    a = V(510)

    def slot(lk, info):
        dk, witness = split(info)
        functional = use(inst(good, k, lk), dk)

        def value(lw, proof):
            actual, exclusion = split(proof)

            def low(lt, dt, lx, ly, tx, ty):
                high = H(flip(D.succmul(M.span, x)), D.add_l(mul(M.span, x), ly))
                bound = lt_le(lt_le(high, D.times_l(M.pos, D.discard(x, M.span, lx))), cap)
                answers = inst(recovered, M.offset(x, y), bound)
                truth = pair(*M.agreement(k, t, x, y, w, lk, lt, lx, ly, lw, dk, dt, tx, ty, actual))
                return Y0.compose(Y0.symmetry(answers), truth)
            lt, lx, ly = map(hyp, [LT(t, suc(M.L0)), LT(x, M.span), LT(y, M.span)])
            _, dt, tx, ty = map(hyp, M.tagged(k, t, x, y))
            bitwise = low(lt, dt, lx, ly, tx, ty)
            all_ = gen(t, intros([lt.f, dt.f], intro_all([(x, M.span), (y, M.span)], intros([tx.f, ty.f], bitwise))))
            assert all_.f == allbits(k, w)
            accepted = use(proj(inst(functional, w, lw), 1), all_)
            la = hyp(LT(a, w))
            proposal = hyp(raw(p, k, a))
            alt = use(proj(inst(functional, a, lt_trans(la, lw)), 0), proposal)
            # If a smaller word is accepted, some bit differs, and both
            # labels of that bit and the current slot are available.
            def limit(h):
                return lt_le(h, hyp(M.frame[-1]))
            neq = prove_by_contra(EQ(w, a), H(hyp(EQ(w, a)), la), pa(15, a))
            diff = use(many(M.diff, (w, limit(lw)), (a, limit(lt_trans(la, lw)))), neq)

            def lost(lt, info):
                dt, bad = split(info)

                def one(lx, tx, ly, ty):
                    def read(pr):
                        return apply(many(use(inst(pr, t, lt), dt), (x, lx), (y, ly)), tx, ty)
                    agreement = Y0.compose(Y0.symmetry(read(all_)), read(alt))
                    return absurd(agreement, bad, LT(w, w))
                ex = use(inst(M.cover, k, lk), dk)
                ey = use(inst(M.cover, t, lt), dt)
                return get(ex, x, lambda *b: get(ey, y, lambda *r: one(*b, *r)))
            impossible = get(diff, t, lost)
            least = intro_all([(a, w)], prove_by_contra(proposal.f, impossible, pa(15, w)))
            left0 = pair(accepted, least)
            target = M.graph(p, k, w)
            _, fst, snd = W.expr[target]
            assert left0.f == fst
            graph0 = Fact(target, left0.ctx, line('or', line('w', left0.n, snd), fst, snd))
            return absurd(graph0, exclusion, LT(p, p))
        return get(witness, w, value)
    contradiction = get(inst(M.avoids, p, lp), k, slot)
    return intro_all([(p, M.B)], prove_by_contra(good.f, contradiction, pa(15, p)))


def prev():
    def atom(a, b):
        if b == W.Z:
            return M.data(a)
        return R(a, b)
    return guards_of(at(expand.copy('advice', atom), *params))


def close0(pr):
    return gens(M.pars + params, intros([*M.frame, cap.f], pr))


def inputs():
    r = V(570)
    return Ball(r, C.a.Y, same(M.data(r), decode(r)))


def conclusion(pr):
    axis = [(c, T.n), (z, C.m), (label, suc(T.q))]
    goal = PP.exists_(axis, claim())

    def found(lc, lz, ll, truth):
        assert truth.f == inputs()
        return intro_exists(goal, [(c, lc), (z, lz), (label, ll)], no_row(truth))
    return wrap_ex(pr, [c, z, label], found)


def build():
    hs, out = prev()
    print('substituted', flush=True)
    return close0(intros(hs, conclusion(out)))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(build())
