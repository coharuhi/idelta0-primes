"""Close the three premises and emit one proof of the original WPHP sentence."""
from combine_streams import join
import sys


if __name__ == '__main__':
    join('materialized', sys.argv[1])
