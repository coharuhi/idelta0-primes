"""Cut together already emitted certificates, sharing literal subproofs."""
from combine_streams import join
import sys


if __name__ == '__main__':
    join('drift_bound', sys.argv[1])
