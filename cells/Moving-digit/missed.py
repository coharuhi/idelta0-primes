"""Instantiate the partial-reader theorem at the moving-digit decoder."""
import sys
from pathlib import Path
import digit
import reader


def configure():
    # Use the same threshold games and digit tests as the direct matrix.
    # Run the cell predicate inside the decoder without the outer selector.
    digit.install()
    return digit.moving_cell


if __name__ == '__main__':
    reader.packed.install()
    reader.main(Path(sys.argv[1]), sys.argv[2], configure)
