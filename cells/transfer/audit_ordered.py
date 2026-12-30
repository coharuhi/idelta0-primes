"""Reconstruct the numerical tests and the two orders of the same window."""
from audit_windowed import Audit as Previous
from audit_placement import Ordered
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.windows,self.other=[Ordered(self,b) for b in (False,True)]
        for w in (self.windows,self.other):w.n=self.L

    def window(self,post):return self.other if post else self.windows

    def parameters(self):return [*super().parameters(),self.windows.layout.r]

    def inputs(self):
        return [*super().inputs(),self.windows.top_mask(),*self.windows.layout.shape()]

    def premises(self,row):
        self.row_graph=row
        return [self.terminal(self.slot(self.J,self.w))]

    def generated(self,u,x):
        w=self.windows
        # The generator part of the unshifted final sample, without the test.
        body=self.after(w.test(w.steps,self.zero,self.zero,u,'plain'))
        graph,_=self.pair(body)
        return self.change(graph,{w.V(7104):x})

    def numerical_test(self,post,j,x):
        w=self.window(post)
        a,y=self.variables(7504,2)
        hit=self.rel(self.add(w.stages,self.inc(j) if post else j),y)
        law=self.imp(self.rel(self.new,a),hit) if post else self.imp(hit,self.rel(self.old,a))
        test=self.imp(w.ordered(j,a,x,y),law)
        return self.every(a,self.L,self.every(y,self.X,test))

    def merges(self):
        j,u,x=self.variables(7506,3)
        body=self.conj(self.generated(u,x),*self.requirements(),*self.links(self.row_graph),
                       self.numerical_test(False,j,x),self.numerical_test(True,j,x))
        row=self.some(x,self.X,self.some(self.offset,self.X,self.some(self.M,self.inc(self.limit),body)))
        return self.every(j,self.J,self.every(u,self.P,row))

    def word_inputs(self,score):
        return [*super().word_inputs(score),self.merges()]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
