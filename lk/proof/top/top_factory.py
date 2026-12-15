"""Assemble the dependency proofs and close the open premises using cuts."""
from combine_streams import join
import sys


if __name__ == '__main__':
    join('top_ready', sys.argv[1])
