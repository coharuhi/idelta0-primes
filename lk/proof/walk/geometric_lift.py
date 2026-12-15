"""Close all dependencies for simultaneous lift and reduction, in the ordinary core calculus."""
from geometry import *


def prove():
    return assemble('common_lift')


if __name__ == '__main__':
    certify(prove)
