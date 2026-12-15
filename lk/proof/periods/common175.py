"""Close the uniform 52-guard two-pass theorem. The code follows all arithmetic parameters."""
from source175 import *


def prove():
    fields = [*vv(2919, 24), V(3180), V(2888), V(2889)]
    linked = apply(at(previous('wordxor'), *fields), previous('registered'), previous('doublepass'))
    return gens(fields, linked)


if __name__ == '__main__':
    run(prove)
