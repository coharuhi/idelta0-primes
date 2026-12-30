"""Audit every sampled stage test as a formula of actual padded rows.
Use the grid and merge grammar, with neither of the old endpoint premises.
"""
from audit_joined import Audit as Grid
from audit_terminal import Audit as Previous
from audit_placement import Ordered
from audit_cell_edges import Cell
import sys


class CellWindow(Ordered):
    def stage(self,j,y):
        a,r=self.a,self.layout.r
        f=a.cells
        i,t,b,d=a.variables(7702,4)
        k=self.V(7701)
        here=self.bit(f.Q,b,a.add(a.mul(i,r),k))
        there=self.bit(a.X,y,self.at(a.inc(a.add(j,i)),k))
        match=a.every(k,r,self.iff(here,there))
        block=a.every(i,a.J,a.imp(a.lt(a.add(j,i),a.J),match))
        hs=[a.scale(j,t),a.lt(a.mul(b,t),f.Q),block,a.last.digit(j,y,d)]
        trial=a.close([],hs,f.passes(y,b,t,d))
        return a.every(t,a.inc(f.Q),a.every(b,f.Q,a.every(d,a.q,trial)))


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.windows,self.other=[CellWindow(self,p) for p in (False,True)]
        for w in (self.windows,self.other):w.n=self.L
        self.cells=Cell(self,self.K,self.A,self.windows.stages)

    def scale(self,j,t):
        w=self.windows
        return self.change(w.hypotheses[0],{self.X:t,self.H:self.mul(j,w.layout.r)})

    def parameters(self):return [*super().parameters(),*self.cells.args]

    def inputs(self):
        Q=self.cells.Q
        return [*super().inputs(),self.scale(self.J,Q),self.lt(self.one,Q),*self.cells.pad.inputs()[:2]]

    def word_inputs(self,score):
        grid=Grid.word_inputs(self,score)[:-2]
        return [*grid,self.description(False),self.description(True),self.merges(),
                *self.cells.pad.inputs()[2:]]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
    print('All stage tests use padded rows. Both mask menus and both numerical comparisons confirmed.')
