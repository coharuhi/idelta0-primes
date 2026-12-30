"""Recognize the survivor formula and insist on no local merge hypothesis."""
from audit_projected_merge import Audit as Previous
from audit_schedule import Schedule
from audit_products import BitSyntax
from audit_joined import Audit as Grid
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        f=self.cells
        f.select=Schedule(self,BitSyntax(self),f.N,f.Q,self.J,f.select.base,f.palette,
                          self.prod,self.windows.pitch)

    def counter(self,name,*args,**kwargs):
        if name in ('occupied colours of padded cells','occupied child positions','row'):
            extra=[self.J,self.windows.pitch,self.windows.layout.r,self.fields[2]]
            kwargs['extra']=[*kwargs.get('extra',()),*extra]
        return super().counter(name,*args,**kwargs)

    def word_inputs(self,score):
        grid=Grid.word_inputs(self,score)[:-2]
        return [*grid,self.description(False),self.description(True),*self.cells.pad.inputs()[2:]]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
