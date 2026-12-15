"""One implication from drift, design, and the common family to the fixed doubling target."""
from combine_streams import join
import sys


if __name__ == '__main__':
    join('interval_close', sys.argv[1])
