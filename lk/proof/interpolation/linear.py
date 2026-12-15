"""Finite polynomial constructions by appending one coefficient at a time."""
from append import *
import append as AP


def load_linear(path, source='append'):
    global h, q, K, Z, O, cap, lin, pad
    AP.load(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap
    if 'linear' in E0.pieces:
        lin, pad = split(E0.pieces['linear'])


def mix(a, u, b, v):
    return plus(times(a, u), times(b, v))


class Program:
    """A succession of existential word choices, followed by one identity.
    Coefficient values and codes are chosen before the test point is fixed."""

    def __init__(self, t, *known):
        self.t = t
        self.s = scope(*known)
        self.elims = []
        self.rows = []

    def arg(self, c):
        return self.s.arg(c)

    def code(self, P):
        return s_arg(self.s, P, K)

    def bind(self, proof, k, rhs):
        P = V(3100 + len(self.elims))
        require(len(self.elims) < 100, 'out of code labels')
        _, name, f = W.expr[proof.f]
        body = W.sub(f, name, P)
        l = hyp(LT(P, K))
        self.s.provide(l)
        info = hyp(-W.expr[-body][2])
        self.elims.append((proof, P))
        self.rows.append((P, k, rhs, info))
        return P

    def assume(self, P, k, rhs, proof):
        self.rows.append((P, k, rhs, proof))

    def const(self, c):
        v, b = self.arg(c)
        return self.bind(inst(AP.head, v, b), Z, v)

    def append(self, P, i, lt, c):
        v, b = self.arg(c)
        pr = many(AP.tail, (i, lt), self.code(P), (v, b))
        return self.bind(pr, suc(i), plus(v, times(self.t, ev(P, i, self.t))))

    def lift(self, P, i, lt):
        return self.bind(many(pad, (i, lt), self.code(P)), suc(i), ev(P, i, self.t))

    def mix(self, k, lk, a, P, b, Q):
        u, r = self.arg(a)
        v, l = self.arg(b)
        pr = many(lin, (k, lk), self.code(P), self.code(Q), (u, r), (v, l))
        return self.bind(pr, k, mix(u, ev(P, k, self.t), v, ev(Q, k, self.t)))

    def finish(self, goal, P, k, expression, extra=lambda s: []):
        s = self.s
        outer = s.rec
        s.rec = []
        rules = [point_read(s, self.t, ev(R, j, self.t), rhs, info) for R, j, rhs, info in self.rows]
        ans = s.establish(ev(P, k, self.t), expression, *rules, *extra(s))
        proved = expression_result(goal, P, self.code(P)[1], self.t, s, ans)
        for proof, w in reversed(self.elims):
            proved = get(proof, w, lambda l, f: cut(l, cut(f, proved)))
        s.rec = outer
        return s.finish(proved)


def linear():
    d, P, Q, a, b, R, t, i, X = vv(1880, 9)
    line = lambda j: mix(a, ev(P, j, t), b, ev(Q, j, t))
    coeff = lambda j: mix(a, dig(P, j), b, dig(Q, j))
    claim = lambda j: word_rule(t, R, j, line(j))

    def base(_):
        p = Program(t, at0())
        Y = p.const(coeff(Z))
        return p.finish(claim(Z), Y, Z, line(Z), lambda s: [begin(s, P, t), begin(s, Q, t)])

    def step(lt, cond, prev):
        ih = restrict(i, d, lt_trans(lt, at(D.gt, d)), carg(d)[1])
        ih0 = lt_le(lt, D.from_succ(d, h, carg(d)[1]))

        def got(lx, info):
            p = Program(t, lx, ih, add_lt(ih0, O))
            p.assume(X, i, line(i), info)
            Y = p.append(X, i, ih0, coeff(suc(i)))
            return p.finish(claim(suc(i)), Y, suc(i), line(suc(i)),
                          lambda s: [advance(s, P, i, t, ih0), advance(s, Q, i, t, ih0)])
        return get(prev, X, got)
    facts = prefix_induction(i, d, claim, base, step)
    return S.close([(d, cap), (P, K), (Q, K), (a, q), (b, q)], inst(facts, d, at(D.gt, d)))


def padding():
    d, P, R, t, i, X = vv(1890, 6)
    claim = lambda j: word_rule(t, R, suc(j), ev(P, j, t))
    room = hyp(LT(d, h))

    def base(_):
        lh = le_lt(pa(5, d), room)
        p = Program(t, at0(), add_lt(lh, O))
        Y = p.append(p.const(Z), Z, lh, dig(P, Z))
        return p.finish(claim(Z), Y, suc(Z), ev(P, Z, t), lambda s: [begin(s, P, t)])

    def step(lt, cond, prev):
        lh = le_lt(D.discard(i, d, lt), room)
        ih = lt_trans(at(D.gt, i), lh)

        def got(lx, info):
            p = Program(t, lx, lt_trans(ih, at(D.gt, h)), add_lt(ih, O), add_lt(lh, O))
            p.assume(X, suc(i), ev(P, i, t), info)
            Y = p.append(X, suc(i), lh, dig(P, suc(i)))
            return p.finish(claim(suc(i)), Y, suc(suc(i)), ev(P, suc(i), t),
                            lambda s: [advance(s, P, i, t, ih)])
        return get(prev, X, got)
    return S.close([(d, h), (P, K)], inst(prefix_induction(i, d, claim, base, step), d, at(D.gt, d)))


def prove():
    return S.theorem(pair(E0.prev, pair(linear(), padding())))


if __name__ == '__main__':
    import sys
    load_linear(sys.argv[1])
    W.finish(prove())
