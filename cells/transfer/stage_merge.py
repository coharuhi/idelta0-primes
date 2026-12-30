"""Apply the chosen edit construction to short and long requests."""
from column_merge import main,columns,tune
import sys


def stages(base):
    from stage_rows import StageRows
    class WithStages(StageRows,columns(base)):pass
    return WithStages


def finish_stages(C,p):
    from stage_rows import StageTuning
    return tune(C,p,factory=StageTuning)


if __name__=='__main__':main(*sys.argv[1:],extend=stages,finalize=finish_stages)
