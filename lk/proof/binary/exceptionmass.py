"""Install the concrete divisor matrices in S324 to obtain at least m exceptional columns."""
from rowgap import *
from rowshift import mrow, exceptional, assignment


def full_frame(m):
    return [*matrix_frame(m), LT(mul(CT.high, mul(m, W.O)), CT.frm[1])]


class MatrixDomain(ShortDomain):
    def __init__(self):
        super().__init__()
        self.gap = self.prior('rowgap')
        self.inj = self.prior('rowshift')
        self.cover = self.prior('rowcover')


def prove():
    mod = MatrixDomain()
    m = V(3091)
    j = V(2662)
    n = width(m)
    hs = full_frame(m)
    dm = hyp(dy(m))

    def edit(x, v):
        tag, args = locate(x)
        if tag in (222, 223) and len(args) == 2 and v == W.Z:
            return (mrow if tag == 222 else lowerrow)(m, *args)
        if tag == 224 and len(args) == 1 and v == W.Z:
            return exceptional(m, *args)
        if tag == 225 and len(args) == 2:
            return assignment(m, *args, v)
        return R(x, v)
    raw = expand.copy('column_injection', edit)
    rule = law(raw, *CT.frm, m, n, *map(hyp, [*frame(m)[:-1], hs[-1]]))
    rows = law(mod.gap, *CT.frm, m, *map(hyp, matrix_frame(m)))
    one, fiber = split(law(mod.inj, m, dm, j))
    more = law(mod.cover, m, dm, j)
    no = hyp(-exceptional(m, j))
    assigns = intro_all([(j, n)], pair(one, intro(no.f, pair(fiber, use(more, no)))))
    return mod.finish(gens([*CT.frm, m], intros(hs, apply(rule, rows, assigns))))


if __name__ == '__main__':
    run(prove)
