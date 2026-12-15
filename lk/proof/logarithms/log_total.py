"""The fixed arithmetic formula is total and single valued, including at X=1."""
from log_exists import *


def prove(available, lemmas):
    X, k, j, h, m = vv(1310, 5)
    good = hyp(LT(W.Z, X))
    goal = Bex(k, X, AND(log_graph(X, k), W.A(j, IF(log_graph(X, j), EQ(j, k)))))

    def finish(lh, lm, lk, data):
        logged = proj(data, 0)
        other = hyp(log_graph(X, j))
        same = proj(law(proj(lemmas, 1), X, j, k, other, logged), 0)
        return give(goal, k, lk, pair(logged, gen(j, intro(other.f, same))))
    result = wrap_ex(law(available, X, good), [h, m, k], finish)
    return gen(X, intro(good.f, result))


if __name__ == '__main__':
    certify(prove)
