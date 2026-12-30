"""An occupied-colour rank replaces the auxiliary marks in every cell."""
from collision import main
import sys


def ranked(parent):
    from occupied_cells import OccupiedCells
    from write import V

    class Ranked(parent):
        def make_cells(self):return OccupiedCells(self.C,self.K,self.A,V(7431))

        def shown(self):return [self.cells.laws,*super().shown()]
    return Ranked


if __name__=='__main__':main(*sys.argv[1:],extend=ranked)
