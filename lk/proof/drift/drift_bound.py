"""Cut together already emitted certificates, sharing literal subproofs."""
from combine_streams import join
import sys


if __name__ == '__main__':
    join('section_motion', sys.argv[1])
