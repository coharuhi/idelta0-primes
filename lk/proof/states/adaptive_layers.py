"""Insert the bounded adaptive endpoint into every occurrence in the projection and interval proof."""
from adaptive import *
from moved_layers import conditions, sizes, IB, AC


def prescribed(q, Q, J, b):
    def f(j, h, x, v):
        return literal(213, [q, Q, J, b, j, h, x], v)

    def e(j, Y, w, t, y, u):
        return literal(209, [q, Q, J, b, j, Y, w, t, y], u)
    return f, e


def open_instances(args, params):
    q, m, Q, J, C, b = fields = vv(2751, 6)
    F, E = prescribed(q, Q, J, b)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 186 and len(args) == 20:
            return endpoint0(q, m, Q, J, C, *args[17:], v, F)
        if tag == 209 and len(args) == 22:
            return E(*args[17:], v)
        return R(t, v)

    def graphs(t, v):
        tag, args = PN.locate(t)
        if tag == 213 and len(args) == 3:
            return F(*args, v)
        if tag == 209 and len(args) == 5:
            return E(*args, v)
        return R(t, v)

    def run(name, edit, values):
        return at(gens(fields, at(expand.copy(name, edit), *values)), *args)
    smaller = run('adaptive', graphs, args)
    print('endpoint inserted', W.proofs, flush=True)
    larger = run('moved_layers', edit, params)
    print('layers inserted', W.proofs, flush=True)
    return smaller, larger


def body(form, idx, n=0):
    # Recover a formula below its displayed bounded quantifiers and hypotheses.
    for x, b in idx:
        op, i, k = W.expr[-form]
        assert op == 'E' and i == x and W.expr[-k][:2] == ('|', -LT(x, b))
        form = W.expr[-k][2]
    hs = []
    for _ in range(n):
        op, i, form = W.expr[form]
        assert op == '|'
        hs.append(-i)
    return hs, form


def parts(f, n):
    out = []
    for _ in range(n - 1):
        op, i, k = W.expr[-f]
        assert op == '|'
        out.append(-i)
        f = -k
    return [*out, f]


def prove():
    b, q, Q, J, r, j, i, p = IB.b, IB.q, IB.Q, IB.J, IB.r, IB.j, IB.i, IB.p
    m, gamma = vv(1400, 2)
    d, aux, Y, a = V(976), V(977), V(1480), V(3402)
    _, C, A, e = sizes(q, d)
    L = rep(Q, 16)
    params = [b, *AC.frm, aux, q, Q, J, d, m, gamma]
    args = [q, m, Q, J, C, b]
    smaller, larger = open_instances(args, [*params[:-3], L, d, m, gamma])
    guards = conditions(larger, 20)
    old = guards.pop()
    facts = conditions(smaller, 9)
    assert guards[12:17] == facts[:5]
    init = conj(*facts[-3:])

    def pc(n):
        if n == 1:
            return proj(hyp(guards[14]), 0)
        a = pc(n // 2)

        def pos(p, q):
            return D.L(pa(9, D.data(p)[1]), D.mul_l(p, q))
        t = pos(a, a)
        return t if n % 2 == 0 else pos(pc(1), t)
    posC = D.L(pa(9, square(q)), D.mul_l(pc(2), pc(12)))
    assert posC.f == facts[5]
    identity, single, push = split(apply(smaller, *map(hyp, facts[:5]), posC, *split(hyp(init), 3)), 3)
    # Strip exactly the three now-proved endpoint clauses.
    rows = [(r, suc(square(q)))]
    size, bundle = body(old, rows, 3)
    base, step, top = parts(bundle, 3)
    ip = [(i, Q), (p, L)]
    ok0, base0 = body(base, ip, 1)
    _, trees = parts(base0, 2)
    idx = [(j, J), *ip]
    ok1, levels = body(step, idx, 1)
    positions = [(Y, suc(Q))]
    rankhs, local = body(levels, positions, 2)
    par, children, labels = parts(local, 3)
    entries = [(a, q)]
    _, label = body(labels, entries)
    one, two, three, _, drift, joint = parts(label, 6)
    head = parts(top, 2)[0]
    reduced = Ball(a, q, conj(one, two, three, drift, joint))
    data = every(rows, size, conj(every(ip, ok0, trees),
          every(idx, ok1, every(positions, rankhs, conj(par, children, reduced))), head))
    start, law, end = split(apply(many(hyp(data), *slots0(rows)), *map(hyp, size)), 3)
    # Rebuild the old premise using only proved properties and the retained clauses.
    lj, _, lp = [v for _, v in slots0(idx)]
    leaf = use(many(start, *slots0(ip)), hyp(ok0[0]))
    first = intro_all(ip, intros(ok0, pair(inst(single, p, lp), leaf)))
    block = use(many(law, *slots0(idx)), hyp(ok1[0]))
    pt, sub, tag = split(apply(many(block, *slots0(positions)), *map(hyp, rankhs)), 3)
    f, g, h, r0, s0 = split(inst(tag, a, hyp(LT(a, q))), 5)
    transition = apply(many(push, (j, lj), (p, lp), *slots0(positions)), *map(hyp, rankhs))
    all0 = intro_all(entries, pack(f, g, h, transition, r0, s0))
    mid = intro_all(idx, intros(ok1, intro_all(positions, intros(rankhs, pack(pt, sub, all0)))))
    complete = intro_all(rows, intros(size, pack(first, mid, pair(end, identity))))
    assert complete.f == old
    result = apply(larger, *map(hyp, guards), complete)
    need = AND(init, data)
    result = cut(proj(hyp(need), 0), cut(proj(hyp(need), 1), result))
    return gens(params, intros([*guards, need], result))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
