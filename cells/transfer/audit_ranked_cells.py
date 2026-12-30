"""Audit every sampled stage against the counter of occupied colours."""
from audit_collision import Audit as Previous
from audit_occupied_cells import RankedCell
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.cells=RankedCell(self,self.K,self.A,self.windows.stages)

    def public(self,part):
        laws,rest=self.pair(part)
        self.cells.read_count(laws)
        return super().public(rest)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
