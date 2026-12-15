"""Reconstruction uses only offsets, flags, and the current input."""
from panel import *
import panel as F, column


def init4(path):
    init3(path)
    declare()


def declare():
    global Z, O, h, B, U, m, K, n, Q, J, i, s, d, cap, total, M, current, pars
    Z, O, K = W.Z, W.O, C.K
    h, B, U, m, n, Q, J, i, s, d = C.parameters
    cap, total, M = L.cap, L.total, F.M
    current = V(2640)
    pars = [h, B, U, m, n, Q, J, s, M, current]


def label(v, b, a):
    return column.graph(n, Q, v, b, a)


def other(t, a):
    return R(sums.address(5, [t, a]), W.Z)


def hard(x):
    return R(sums.address(6, [x]), W.Z)


def mask(z, t, a, v):
    chosen = label(v, current, a)
    return AND(IF(chosen, inputbit(z, t)), IF(-chosen, other(t, a)))


def reads(b, z, x):
    t, a, v = vv(2641, 3)
    return Ball(t, J, Ball(v, B, Ball(a, Q, chain(T.read(s, t, v), label(v, b, a),
                    iff(inputbit(x, t), mask(z, t, a, v))))))


def output(i, z):
    b, x = vv(2644, 2)
    return Bex(b, n, Bex(x, M, conj(EQ(add(b, suc(i)), current), reads(b, z, x), hard(x))))


def depends():
    j, z, f = vv(2560, 3)
    return Ball(j, n, Ball(z, M, Ball(f, M, IF(same_input(j, z, f), iff(output(j, z), output(j, f))))))


def prove():
    j, z, f = vv(2560, 3)
    b, x = vv(2644, 2)
    t, a, v = vv(2641, 3)
    pn, pq = hyp(LT(Z, n)), hyp(LT(Z, Q))
    labels = apply(at(reuse.copy('column'), n, Q), pn, pq)
    same = hyp(same_input(j, z, f))

    def transfer(z, f, reverse):
        def found(lb, lx, data):
            eq, law, bit0 = split(data, 3)
            lt, lv, la = map(hyp, [LT(t, J), LT(v, B), LT(a, Q)])
            tag, used = map(hyp, [T.read(s, t, v), label(v, b, a)])
            before = apply(many(law, (t, lt), (v, lv), (a, la)), tag, used)
            m0, m1 = mask(z, t, a, v), mask(f, t, a, v)
            chosen = label(v, current, a)

            def change(z0, f0, g):
                def chosen0(hit):
                    e = flip(eq)
                    on = cut(e, cut(hit, W.subst_lemma(V(2650), label(v, V(2650), a), *D.data(e))))
                    usecol = proj(proj(at(labels, v), 1), 1)
                    collision = apply(inst(at(usecol, b, suc(j)), a, la), used, on)
                    marked = give(flag(j, t), v, lv, pair(tag, collision))
                    link = use(inst(same, t, lt), marked)
                    if reverse:
                        link = reflect(link)
                    if f0 == z:
                        link = reflect(link)
                    src = use(proj(g, 0), hit)
                    return use(proj(link, 0), src)

                def keep(miss):
                    return use(proj(g, 1), miss)
                return pair(intro(chosen, chosen0(hyp(chosen))), intro(-chosen, keep(hyp(-chosen))))
            agree = equiv(m0, m1, change(z, f, hyp(m0)), change(f, z, hyp(m1)))
            after = intro_all([(t, J), (v, B), (a, Q)], intros([tag.f, used.f], combine_iff(before, agree)))
            return intro_exists(output(j, f), [(b, lb), (x, lx)], pack(eq, after, bit0))
        return wrap_ex(hyp(output(j, z)), [b, x], found)
    same_outputs = equiv(output(j, z), output(j, f), transfer(z, f, False), transfer(f, z, True))
    out = intro_all([(j, n), (z, M), (f, M)], intro(same.f, same_outputs))
    assert out.f == depends()
    return gens(pars, intros([pn.f, pq.f], out))


if __name__ == '__main__':
    init4(sys.argv[1])
    W.finish(prove())
