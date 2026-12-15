"""Read the actual test family out of the verified uniform statement."""
from joined import *
from indexed import cut_bex
from common_anchor import parts
from functools import cache


def tail(f):
    return W.expr[f][2]


def arg(f):
    return -W.expr[f][1]


def first0(f):
    return -W.expr[-f][1]


def rest0(f):
    return -W.expr[-f][2]


def unall(f):
    return -W.expr[-f][2]


def allbody(f):
    return tail(unall(f))


def initial():
    hs, out = open0(at(load_goal('joined'), *constants()), 39)
    return hs, out


def rootform():
    hs, out = initial()
    parts = cut_bex(out.f)
    for i in range(8):
        parts = rest0(parts)
    for i in range(6):
        parts = allbody(parts)
    for i in range(2):
        parts = unall(parts)
    for i in range(2):
        parts = tail(parts)
    for i in range(3):
        parts = cut_bex(parts)
    return [pr.f for pr in split(hyp(parts), 4)[:3]]


def testbody(f):
    @cache
    def inside(f):
        if f < 0:
            return inside(-f)
        op, *xs = W.expr[f]
        if op == 'v':
            return
        if op == 'G':
            return f
        for a in xs:
            p = inside(a)
            if p is not None:
                return p
    g = inside(f)
    *_, i, y, w = W.expr[g]
    total = tail(first0(w))
    inc = arg(allbody(total))
    truth = arg(first0(inc))
    return i, truth


def bitdata():
    rs = rootform()
    i, t = testbody(rs[1])
    val = W.sub(t, F.y0, F.y)
    assert W.sub(val, F.current, suc(F.current)) == testbody(rs[0])[1]
    assert W.sub(val, F.y, F.y1) == testbody(rs[2])[1]
    return i, val


if __name__ == '__main__':
    setup0('/dev/null')
    rs = rootform()
    print([show(t, 3) for t in rs])
    i, f = bitdata()
    print(show(i), show(f, 5))
    print('free', [x for x in range(4096) if W.masks[abs(f)] & (1 << x)])
