"""Checked start and successor for weighted interval scans."""
from sweep import *


def template(next_step):
    s, t, i, z, limit, width, amplitude = vs(530, 7)
    home = Actual(maxima={'weight': limit, 'prev': amplitude})
    S.limits.update({s: None, t: None, i: home.H})
    wt = atom('weight', 1)
    args = [limit]
    if next_step:
        args.extend([width, amplitude])
        a = atom('prev', 2)
        initial = given('interval starts at zero', [s], eq(a(s, W.Z), W.Z))
        delta = given('interval step', [s, t], change(inrange(s, t, add(s, width)), a(s, t), a(s, suc(t)), wt(t)))
        old = Bag(read=a, zero=initial, step=delta, width=width)
        new = concatenate(s, t, i, wt, old, 'next')
    else:
        new = identity(s, t, z, wt)
    term = new.read(s, t)
    tab = term.parts[0]

    def activate(pr):
        return abstract(at(pr, *term.parts[1]), [s, t])
    v, w = vs(1570, 2)

    def canon(pr, *xs):
        at0 = at(pr, *term.parts[1])
        pairs = [(x, home.B) for x in xs]
        body = many(at0, *[(x, hyp(LT(x, n))) for x, n in pairs])
        return abstract(intro_all(pairs, body), [s, t])
    # Exactly the five assumptions for 'prev' in the successor template.
    return close(args, pack(activate(home.totals[tab]), canon(home.limits[tab], v),
                            canon(home.unique[tab], v, w), new.zero.pr, new.step.pr))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(template(sys.argv[2] == 'step'))
