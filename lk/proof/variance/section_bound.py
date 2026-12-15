"""A single closed stream for the paid variance step and all the trees it uses."""
from combine_streams import join
import sys


if __name__ == '__main__':
    join('section_payment', sys.argv[1])
