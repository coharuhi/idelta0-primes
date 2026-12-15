"""Supply the two ranks and the short frame simultaneously, for every b>1."""
from sized import *


def prove():
    b, h, m = vv(1090, 3)
    big = hyp(LT(W.O, b))
    B = rep(radix(h), 20)
    target = Bex(h, suc(limit(b)), Bex(m, B, conj(oldradix(b, h), stop(b, h), *family(b, h, m), level_data(b, h))))
    stop0 = at(reuse.copy('stopping'), b)
    sized = at(reuse.copy('sized'), b, h)
    synced = at(reuse.copy('synchronized'), b, h)

    def take(lh, data):
        old, no = split(data)

        def finish(lm, hyp0):
            fields = split(hyp0, 12)
            levels = apply(synced, big, fields[7], no)
            return intro_exists(target, [(h, lh), (m, lm)], pack(old, no, *fields, levels))
        return get(use(sized, old), m, finish)
    return gen(b, intro(big.f, get(stop0, h, take)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
