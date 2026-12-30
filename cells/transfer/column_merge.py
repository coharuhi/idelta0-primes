"""Read the actual long columns of the first missed edit."""
from output_merge import main,outputs,tune
import sys


def columns(base):
    from edit_rows import EditedRows
    class WithEdits(EditedRows,outputs(base)):pass
    return WithEdits


def finish_columns(C,p):
    from edit_rows import EditTuning
    return tune(C,p,factory=EditTuning)


if __name__=='__main__':main(*sys.argv[1:],extend=columns,finalize=finish_columns)
