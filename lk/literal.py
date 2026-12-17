"""Stack-safe proof writer for long formulas. Only ordinary LK lines are emitted.

The primitive verifier is separate. This module is used only by the literal
writers, after write.run has opened an output with fresh numbering.
"""
import write as W


def install():
    # Visit subproblems in postorder. The tactic then needs at most one
    # table lookup for each immediate subproblem, even on a very long spine.
    def bottom_up(tactic, children):
        done = {}

        def get(*args):
            pending = [args]
            while pending:
                key = pending[-1]
                if key in done:
                    pending.pop()
                    continue
                missing = [k for k in children(*key) if k not in done]
                if missing:
                    pending.extend(reversed(missing))
                else:
                    done[key] = tactic(*key)
                    pending.pop()
            return done[args]

        def clear():
            done.clear()
            if hasattr(tactic, 'cache_clear'):
                tactic.cache_clear()

        get.cache_clear = clear
        return get

    def substitutions(f, x, t):
        if f == x or t == x or not W.masks[abs(f)] & W.masks[x]:
            return
        if f < 0:
            yield -f, x, t
            return
        op, *fields = W.expr[f]
        if op in ('S', 'G'):
            *terms, i, r, g = fields
            if x not in (i, r):
                yield g, x, t
            for u in terms:
                yield u, x, t
            return
        a, b = fields
        if op != 'E':
            yield a, x, t
        yield b, x, t

    def identities(f):
        op, a, b = W.expr[abs(f)]
        if op == '|':
            yield a,
        if op in ('|', 'E'):
            yield b,

    def transports(x, f, s, t):
        if W.sub(f, x, s) == W.sub(f, x, t):
            return
        op, a, b = W.expr[abs(f)]
        if op == '|':
            yield x, a if f > 0 else -a, s, t
        if op in ('|', 'E'):
            yield x, b if f > 0 else -b, s, t

    W.sub = bottom_up(W.sub, substitutions)
    W.identity = bottom_up(W.identity, identities)
    W.subst_lemma = bottom_up(W.subst_lemma, transports)
