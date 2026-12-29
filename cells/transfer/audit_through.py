"""Audit the entire local argument through recovery, with one code bound."""
from audit_recover import Columns
from audit_selector import Catalog
from audit_route import Audit as Route
import sys


class Audit(Columns,Catalog,Route):
    def parameters(self):return [*Route.parameters(self),self.valbase,self.codes,*self.geometry()]
    def inputs(self):return [*Route.inputs(self),self.le(self.sq(self.length),self.H)]
    def needs(self,row):return [*self.premises(row),*self.value_links(),*self.constraints()]

    def claim(self,part):
        row,score,_,rest=self.public(part)
        assert rest==self.close([],self.needs(row),self.restore(score))
        assert self.bounded[abs(rest)]
        print('Local data through recovery of every column confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
