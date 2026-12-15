"""One checked proof of the rank-wise endpoint equivalences and exact recurrence."""
from geometry import *


def prove():
    return assemble('rank_counts')


if __name__ == '__main__':
    certify(prove)
