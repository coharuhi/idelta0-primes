"""Use the two batched path requests inside the full local contradiction."""
from terminal import Terminal
from slices import *


class CompactPaths(Terminal):
    reader_proof='requests_lk'


def prove(C):
    t=CompactPaths(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
