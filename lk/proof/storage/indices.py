"""Insert the arithmetic row decoder, word slots and hard-selected query."""
from leaftests import *
import realpanel as RP, leaftests as LT0, panel as F
from locate import guards_of


def init0(path):
    RP.start(path)
    RP.configure()


def formulas(pr):
    # Opening the two innermost bounds gives a biconditional of the
    # actual decoder and the masked previous-row predicate.
    def conj0(f):
        return -W.expr[-f][2]

    def open0(f):
        return W.expr[-W.expr[-f][2]][2]
    v = W.expr[pr.f][1]
    sub = conj0(W.expr[pr.f][2])
    assertion = open0(open0(sub))
    left = -W.expr[-assertion][1]
    left, right = W.expr[left][1:]
    return v, -left, right


def insert(atom, answer, advice):
    def substitute(a, b):
        try:
            op, args = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        if op == 9 and len(args) == 1:
            return BB.place(args[0], b)
        if b != W.Z:
            return R(a, b)
        if op == 10 and len(args) == 2:
            t = V(2741)
            return Bex(t, BB.u, conj(Y.dy(t), BB.place(args[1], t), bit(t, args[0])))
        if op == 12 and len(args) == 3:
            return W.sub(W.sub(W.sub(atom, advice, args[0]), V(2570), args[1]), V(2571), args[2])
        if op == 13 and len(args) == 2:
            return W.sub(W.sub(answer, V(2570), args[0]), V(2571), args[1])
        if op == 14 and len(args) == 1:
            return literal(6, *args)
        return R(a, b)
    return substitute


def lemma(pr, credit, big, cur, extra):
    table, atom, source = formulas(pr)
    # Keep the abstract input variables outside the bound variables in the substituted graph.
    family = expand.copy('leaftests', insert(atom, source, table), lambda i: 3100 if i == 2000 else i)
    suffix, *context = extra
    u = BB.u
    j = RP.G.current
    A0 = D.data(credit)[0]
    guards = [hyp(LT(x, u)) for x in extra]

    def take(lt, valid):
        fields = [j, suffix, table, *context]
        src = at(family, F.n, F.M, u, A0, *fields)
        result = apply(src, big, credit, cur, guards[0], lt, *guards[1:], valid)
        p0, p1, goal = split(result, 3)
        first, second = vv(3805, 2)
        i0, i1 = D.data(p0)[0], D.data(p1)[0]
        # Replace the two structured index terms, keeping the rest of the statement verbatim.
        @cache
        def name(f):
            if f == i0:
                return first
            if f == i1:
                return second
            if f < 0:
                return -name(-f)
            op, *args = W.expr[f]
            if op in ('0', '1', 'v'):
                return f
            return W.syntax(op, *map(name, args))
        target = Bex(first, A0, Bex(second, A0, name(goal.f)))
        assert not W.masks[target] & W.masks[table]
        return intro_exists(target, [(i0, p0), (i1, p1)], goal)
    return intro_all([(x, u) for x in extra], get(pr, table, take))


def main():
    args = [*F.pars[:-1], *BB.params[4:-1], RP.G.current, RP.price, RP.seed]
    src = at(reuse.copy('realpanel'), *args)
    hs, pr = guards_of(src)
    A0 = V(2815)
    big = hyp(LT(W.O, BB.u))
    credit = hyp(LE(up(BB.u, 3), A0))
    cur = hyp(LT(RP.G.current, BB.u))
    extra = vv(2816, 5)
    real = lemma(pr, credit, big, cur, extra)
    return gens([*args, A0], intros([*hs, big.f, credit.f, cur.f], real))


if __name__ == '__main__':
    init0(sys.argv[1])
    W.finish(main())
