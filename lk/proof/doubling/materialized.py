"""Eliminate the remaining aligned-tree predicate everywhere in the actual LK derivation."""
from guarded_factory import *


def prove():
    concrete = reader()

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag == 336 and len(args) == 16:
            return concrete(*args, v)
        return R(x, v)
    out = expand.copy('family_bridge', edit)
    expected = chain(statement('drift_closed'), statement('top_arithmetic'), statement('guarded_factory'), statement('doubling'))
    distinguish(out.f, expected)
    return out


if __name__ == '__main__':
    run(prove)
