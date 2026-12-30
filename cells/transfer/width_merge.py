"""Use full field-width columns in the combined proof."""
from stage_merge import main,stages,tune
import sys


def widths(base):
    from field_columns import FieldRows
    class WithWidths(FieldRows,stages(base)):pass
    return WithWidths


def finish_widths(C,p):
    from field_columns import FieldTuning
    return tune(C,p,factory=FieldTuning)


if __name__=='__main__':main(*sys.argv[1:],extend=widths,finalize=finish_widths)
