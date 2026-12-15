"""Propagate the joint comparison from aligned leaves to the root."""
from block_compare import *


if __name__ == '__main__':
    run(lambda: compare([False, True, True, True, False, True, False]))
