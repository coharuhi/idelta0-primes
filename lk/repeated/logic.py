"""Small LK fragments used at every node of a matched pair of formulas.

A negative proof reference is an input. Positive ones start at 1 in the
current fragment. All other references are ordinary signed syntax IDs.
"""


def atomic(f, equation):
    return (('eq', *equation, f),) if equation else (('id', f),)


def disjunction(a, b, c, d):
    return (('w', -1, d), ('or', 1, c, d),
            ('w', -2, c), ('or', 3, c, d),
            ('and', 2, 4, -a, -b))


def quantifier(a, b, c, d, z):
    return (('ex', -1, c, d, z), ('all', 1, a, -b, z))
