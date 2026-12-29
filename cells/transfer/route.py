"""The local-to-decoding implication, all arithmetic in one LK derivation."""
from slices import *


class Route(Advice,Freed):
    def __init__(self,C):
        Freed.__init__(self,C)
        self.prepare_advice()

    def premises(self):
        return [*self.assumptions(),*self.structure(),*self.bridges(),*self.table_conditions()]

    def recognize(self):
        *stages,short,long=self.premises()
        bad=apply(self.consequence(),*stages)
        return self.promote(bad,short,long)

    def shown(self):
        rows=close([self.C.offset,self.M],[self.lm],self.laws[0])
        return [rows,self.column_laws,self.raw_laws,self.raw_family,self.certified_laws]


def prove(C):
    t=Route(C)
    claim=close([],t.premises(),t.recognize())
    return close([*t.all_parameters(),*t.fields()],[*t.all_inputs(),*t.extra()],pack(*t.shown(),claim))


if __name__=='__main__':export(prove,*sys.argv[1:])
