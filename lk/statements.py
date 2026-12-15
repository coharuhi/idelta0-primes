"""The closed LK targets. No proof input or generator is used here."""
from notation import (R, abbreviation, both, different, either, equal, every,
                      exists, forall, implies, le, lt, numeral, plus, power,
                      some, times, variable)

zero, one = numeral(0), numeral(1)

# Relativized WPHP. R is a binary predicate symbol with no extra axioms.
n = variable('n', 141)
x, z, y = variable('x', 142), variable('z', 143), variable('y', 144)
twice = plus(n, n)

total, total_tex = abbreviation('Total', n,
    every(x, twice, some(y, n, R(x, y))))

collision, collision_tex = abbreviation('Collision', n,
    some(x, twice, some(z, twice, some(y, n,
        both(R(x, y), both(R(z, y), different(x, z)))))))

wphp = forall(n, implies(lt(zero, n), implies(total, collision)))

# Arithmetic application. All quantifiers here range over numbers.
a, p, k = variable('a', 3015), variable('p', 3016), variable('k', 3017)
d, t = variable('d', 3320), variable('t', 3319)
divides = some(t, plus(p, one), equal(p, times(d, t)))
trivial = either(equal(d, one), equal(d, p))
factors = every(d, plus(p, one), implies(divides, trivial))
prime, prime_tex = abbreviation('Prime', p, both(lt(one, p), factors))

bound = forall(a, implies(le(numeral(6), a),
    some(p, plus(power(a, 11), one), both(lt(a, p), prime))))
unbounded = forall(k, exists(p, both(lt(k, p), prime)))

goals = {'wphp': wphp, 'bound': bound, 'unbounded': unbounded,
         'joint': both(bound, unbounded)}
displays = [total_tex, collision_tex, wphp.tex, prime_tex, bound.tex, unbounded.tex]
