"""Combine slice coding with the full collision derivation."""
from width_merge import main,widths,finish_widths
import sys


def packed(base):
    from packed_rows import PackedRows
    class WithBlocks(PackedRows,widths(base)):pass
    return WithBlocks


if __name__=='__main__':main(*sys.argv[1:],extend=packed,finalize=finish_widths)
