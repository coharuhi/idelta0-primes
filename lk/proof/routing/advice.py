"""Supply the single anchor label as advice. Access to the tensor graph
stays outside the decoder, even when the anchor has no label."""
from routing import *
import routing as T, parity as Y0


def ok(z, j, p, w):
    if w is None:
        return G.valid(z, j, p)
    a, v = vs(3991, 2)
    return Bex(a, T.K, Bex(v, T.q, conj(trace(p, suc(j), a, T.d), bl.read(a, T.d, v), EQ(v, w))))


def dec(y, j, z, w):
    i, p = V(3701), V(3703)
    return Bex(i, C.m, AND(incident(y, i, z, j), Bex(p, T.K, conj(G.Pass.criterion(y, i, p), ok(z, j, p, w), G.starts(p)))))


def correct(y, j, z, w):
    return Y0.iff(grid(y), dec(y, j, z, w))


def parameters():
    D0.ask = lambda x, t: R(address(35, [x, t]), W.O)
    G.Pass.signal = D0.success
    return [*G.params[:5], T.width, *G.params[7:]]


def transfer(y, j, z, w, anchor, reverse):
    i, p = V(3701), V(3703)
    a, v = vs(3991, 2)
    old, new = (w, None) if reverse else (None, w)
    src = dec(y, j, z, old)

    def curve(li, info):
        inc, sel = split(info)

        def poly(lp, body):
            passed, match, positive = split(body, 3)

            def value(la, lv, data):
                history, digit, special = split(data, 3)
                want = EQ(v, w) if new is not None else G.anchor(z, v)
                if w == T.q:
                    if reverse:
                        pr = absurd(L(special, lv), pa(15, T.q), want)
                    else:
                        pr = absurd(give(-anchor.f, v, lv, special), anchor, want)
                elif reverse:
                    pr = rw(flip(special), lambda x: G.anchor(z, x), anchor)
                else:
                    pr = G.unique_label(z, v, w, special, anchor)
                return intro_exists(ok(z, j, p, new), [(a, la), (v, lv)], pack(history, digit, pr))
            newtest = wrap_ex(match, [a, v], value)
            return intro_exists_inner(y, j, z, new, i, li, p, lp, inc, pack(passed, newtest, positive))
        return get(sel, p, poly)
    return intro(src, get(hyp(src), i, curve))


def intro_exists_inner(y, j, z, w, i, li, p, lp, inc, proof):
    sel = Bex(p, T.K, proof.f)
    return give(dec(y, j, z, w), i, li, pair(inc, give(sel, p, lp, proof)))


def advice(prev):
    j, z, y, w = map(V, [556, 557, 570, 3824])
    stem = [(j, T.n), (z, C.m), (w, suc(T.q))]
    goal = PP.exists_(stem, Ball(y, C.a.Y, correct(y, j, z, w)))

    def found(lj, lz, old):
        test = Bex(w, T.q, G.anchor(z, w))

        def emit(u, lu, anchor):
            equiv = inst(old, y, hyp(LT(y, C.a.Y)))
            forward = transfer(y, j, z, u, anchor, False)
            back = transfer(y, j, z, u, anchor, True)
            result = Y0.compose(equiv, pair(forward, back))
            return intro_exists(goal, [(j, lj), (z, lz), (u, lu)], intro_all([(y, C.a.Y)], result))
        return PP.by_cases(test, lambda ex: get(ex, w, lambda lw, a: emit(w, lt_trans(lw, at(D.gt, T.q)), a)),
                           lambda no: emit(T.q, at(D.gt, T.q), no))
    return wrap_ex(prev, [j, z], found)


def build():
    params = parameters()
    hs, out = guards_of(at(reuse.copy('integrated'), *params))
    assert len(hs) == 15
    return gens(params, intros(hs, advice(out)))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(build())
