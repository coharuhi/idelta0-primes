"""Install every shifted term into a common product-grid proof."""
from shifted_family import *
import shifted_family as SF
from original_grid import install


def prove():
    count, u, comp, e, root = SF.count, SF.u, SF.comp, SF.e, SF.root
    pre, facts = elims(at(reuse.copy('shifted_family'), count, u, comp, e, root), 8)
    frame = [*vv(1200, 4), SF.q, V(3401)]
    external = [*frame, SF.n, u, comp, V(851), V(3490)]
    guards, tests, done = install(signed, lambda t: t, external, split(facts, 3), pre[0])
    return gens([*frame[:4], count, frame[5], *external[7:], e, root], intros([*pre, *guards[:11], *guards[12:], *tests], done))


if __name__ == '__main__':
    initialize(sys.argv[1])
    W.finish(prove())
