"""Compare every numerical clause to the independently audited merge."""
from audit_scheduled_merge import Audit as Previous
from audit_reader_sizes import Audit as Sizes
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        f=self.sizing=Sizes(self)
        self.e,self.U,self.Y=self.variables(2861,3)
        H,X,U,Y,e=self.H,self.X,self.U,self.Y,self.e
        self.chosen=[X,H,e,U,self.A,self.J,self.cells.Q,Y]
        h=self.mul(f.num(6),e)
        w=f.window_width(e)
        p,N,T,err,E=f.sizes(H,U,w)
        a,b,c,d,g,l=f.readers(H,X,w,T,Y)
        base,grid,codes=f.origins(X)
        digit=self.double(h)
        choices={4000:H,4006:N,4860:self.A,4902:self.J,4903:w,4904:E,
                 6000:T,6001:err,6101:H,6302:self.sq(U),6409:codes,
                 6550:a,6551:b,6552:c,6554:d,6555:g,6556:l,
                 7120:w,7121:self.sq(U),7350:Y,7380:base,7420:grid,
                 7430:self.mul(f.num(5),digit),7470:digit,7664:self.cells.Q,
                 8120:digit,8121:self.sq(H)}
        self.choices={f.V(k):v for k,v in choices.items()}
        assert set(self.choices)<=set(self.parameters())

    def footprint(self):
        f=self.sizing
        H,X,e,U=self.H,self.X,self.e,self.U
        stage=f.sixth(e,H,U)
        return [self.le(f.num(64),e),f.place(self.mul(f.num(6),e),H),
                *stage[:3],self.le(f.threshold(),H),f.place(H,X),self.eq(self.four(self.A),self.three(H))]

    def numerical(self):
        facts=[self.change(t,self.choices) for t in self.inputs()]
        assert len(facts)==51
        return facts

    def theorem(self):
        clauses=self.every(self.B,self.X,self.conj(*self.numerical()))
        result=self.conj(*self.footprint(),clauses)
        return self.all(self.cells.n,self.fold(self.ex,self.chosen,result))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Audit()
    target=a.read(sys.argv[1])
    intended=a.theorem()
    if target!=intended:
        got,want=target,intended
        for _ in range(9):got,want=a.nodes[abs(got)][2],a.nodes[abs(want)][2]
        for i,(l,r) in enumerate(zip(a.unpair(got,9),a.unpair(want,9))):
            if l!=r and i!=8:raise AssertionError(('ambient data',i))
        got,want=a.cons(l),a.cons(r)
        for i,(l,r) in enumerate(zip(a.unpair(got,51),a.unpair(want,51))):
            assert l==r,('numerical clause',i)
        raise AssertionError('outer quantifiers')
    print('For every n, one simultaneous choice satisfies all 51 numerical conditions of the scheduled merge.')
