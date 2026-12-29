"""Reconstruct the local-to-decoding statement in one pass."""
from audit_slices import Slices,Choice
import sys


class Audit(Slices):
    def parameters(self):return [*Choice.parameters(self),self.d,self.base,self.stride,self.r]

    def inputs(self):return [*Choice.inputs(self),*super().inputs()]

    def premises(self,row):
        return [*self.hypotheses(row),*self.structure(),*self.bridges(),*self.tables()]

    def public(self,part):
        a,b,c,d,e,rest=self.unpair(part,6)
        row=self.rows(a)
        self.columns(b)
        self.raw(c)
        score=self.scores(d)
        count=self.count(e,score)
        return row,score,count,rest

    def claim(self,part):
        row,score,count,rest=self.public(part)
        assert rest==self.close([],self.premises(row),self.outcomes(score,count))
        assert self.bounded[abs(rest)]
        print('Local hypotheses and both isolation outcomes confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
