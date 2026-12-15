"""Link the alignment, leaf, error and endpoint proofs to one implication from S554."""
from combine_streams import join
import sys


if __name__ == '__main__':
    join('projection_errors', sys.argv[1])
