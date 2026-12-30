"""The merge compares actual placed words directly to incidence counts."""
from audit_ranked_cells import Audit as Previous
from audit_count_tests import Direct
import sys


class Audit(Direct,Previous):
    def numerical_test(self,post,j,x):
        w=self.window(post)
        a,y=self.variables(7504,2)
        hit=w.stage(self.inc(j) if post else j,y)
        passes=self.decision(self.row_graph,post,a)
        rule=self.imp(passes,hit) if post else self.imp(hit,passes)
        test=self.imp(w.ordered(j,a,x,y),rule)
        return self.every(a,self.L,self.every(y,self.X,test))

    def merge_facts(self,j,x):
        return [*self.requirements(),self.numerical_test(False,j,x),self.numerical_test(True,j,x)]

    def merges(self):
        j,u,x=self.variables(7506,3)
        body=self.conj(self.generated(u,x),*self.merge_facts(j,x))
        row=self.some(x,self.X,self.some(self.offset,self.X,self.some(self.M,self.inc(self.limit),body)))
        return self.every(j,self.J,self.every(u,self.P,row))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
