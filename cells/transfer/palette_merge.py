"""Substitute the polynomial colouring throughout the collision proof."""
from interpolation_merge import main,interpolated,tune
import sys


def painted(base):
    from palette_rows import PaletteRows
    class WithPalette(PaletteRows,interpolated(base)):pass
    return WithPalette


def finish_palette(C,p):
    from palette_rows import PaletteTuning
    return tune(C,p,factory=PaletteTuning)


if __name__=='__main__':main(*sys.argv[1:],extend=painted,finalize=finish_palette)
