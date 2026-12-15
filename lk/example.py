"""Generate and independently check a short LK proof of equality symmetry."""
from pathlib import Path
from tempfile import TemporaryDirectory

import check
import write as W


def symmetry(x, y):
    assumption = W.EQ(x, y)
    reversed_eq = W.flip(W.hyp(assumption))
    return W.gens([x, y], W.intro(assumption, reversed_eq))


def main():
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'symmetry.lk'
        W.run(path)
        W.finish(symmetry(W.V(0), W.V(1)))
        print(path.read_text(), end='')

        # Give the checker its own target. A writer that proves a different
        # sentence should fail even if all of its inferences are legal.
        x, y = check.make('v', 0), check.make('v', 1)
        formula = check.IF(check.make('=', x, y), check.make('=', y, x))
        target = check.ALL(x, check.ALL(y, formula))
        _, steps, _, _ = check.read(path, target)
        print(f'Checked all {steps} inferences for ∀x ∀y (x = y → y = x).')


if __name__ == '__main__':
    main()
