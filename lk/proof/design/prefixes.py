"""Bounds and positions for the intervals allocated to the differences."""
from actual import *


def build():
    n, T, i, k, z, j = vs(2125, 6)
    S.limits.update({i: n, k: suc(n), z: None, j: None})
    home = Actual({}, dict(weights=T))
    home.binder = lambda t: 12
    wt = atom('weights', 3)
    mass = Scan('base', i, [z, j], wt(z, j, i))
    claim = implies(LT(i, k), le(mass(i) + wt(z, j, i), mass(k)))

    def start(env):
        return intro(LT(i, W.Z), absurd(hyp(LT(i, W.Z)), pa(5, i), form(replace(claim[2], k, W.Z), env)))

    def next_(env, old):
        step = mass.step.use(env, {i: k})

        def before(flag):
            low = use(old, flag)
            new = right(flip(step), D.in_sum(env(mass(k)), env(wt(z, j, k))))
            return le_le(low, new)

        def last(eq0):
            def align(a, b):
                l, p = env.proof(a)
                u, g = env.proof(b)

                def read(t):
                    tab, args = a.sub(i, t).parts
                    return tab.graph(args, env(a))
                proof = rw(eq0, read, p)
                table, args = b.parts
                return flip_table(table, args, env(a), env(b), (l, proof), (u, g))
            eqn = eqop(align(mass(i), mass(k)), align(wt(z, j, i), wt(z, j, k)), add)
            return same_le(trans(eqn, flip(step)))
        lt = LT(i, suc(k))
        return intro(lt, cases(use(at(D.last, i, k), hyp(lt)), before(hyp(LT(i, k))), last(hyp(EQ(i, k)))))
    data = rolling([i], k, n, claim, start, next_)
    end = at_end(data, k, n)
    bound = prove([i], claim[2][0:2] + (mass(),), lambda env: use(end.use(env), env.bound(i, n)))
    p = mass.table
    statements = pack(home.totals[p], home.unique[p], mass.zero.pr, mass.step.pr, gens([z, j], bound.pr))
    return close([n, T], statements)


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
