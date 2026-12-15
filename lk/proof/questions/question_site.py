"""Install the section layout and the four-digit question in the two-pass theorem."""
from context_digit import *


def question_at(fs):
    h, b, m, J, Q, Y, j = fs[:7]
    n0, m0, H, x = fs[7:]
    M, _, loc = site(h, b, Q, Y, n0, m0, H, x)
    K = rep(radix(up(h)), 16)

    @cache
    def edit(t, v):
        tag, args = locate(t)
        if tag == 4 and len(args) == 1:
            return loc(args[0], v)
        if tag == 236 and len(args) == 3 and v == W.Z:
            return coded(K, *args)
        return R(t, v)
    return edit


def prove():
    fs = external()[:11]
    return gens(fs, expand.copy('uniform175', question_at(fs), lambda j: j + 1190 if 2796 <= j <= 2798 else j))


if __name__ == '__main__':
    run(prove)
