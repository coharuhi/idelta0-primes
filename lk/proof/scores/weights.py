from scorecore import *


if __name__ == '__main__':
    init(sys.argv[1])
    out = build()[0]
    params = home_params(S.actual) + vs(1250, 4)
    W.finish(gens(params, at(out, *params)))
