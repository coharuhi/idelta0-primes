"""Recognize the direct family of numbered representatives in every row."""
from audit_matched_merge import Audit as Previous
from audit_collision import Audit as WithInput
from audit_enumeration import Enumeration,Branches,read_count
from audit_register import Register
from audit_stable_cell import agrees
import sys

sys.setrecursionlimit(50000)


class Audit(Register,Previous):
    def __init__(self):
        super().__init__()
        self.args0=self.variables(8116,3)

    def read_base(self):return self.offset

    def counter(self,name,*args,**kwargs):
        if name=='occupied colours of padded cells':kwargs['region']=(3000,3400)
        if name=='occupied child positions':kwargs['region']=(3400,3800)
        return super().counter(name,*args,**kwargs)

    def public(self,part):
        first,colors,other=self.unpair(part,3)
        f=self.cells
        f.read_count(colors)
        self.index_graph=read_count(self,f,first)
        self.board=Enumeration(self,Branches(self,f,*self.args0),self.index_graph)
        return WithInput.public(self,other)

    def rows(self,a):
        f=self.cells
        rule=a
        args=[*self.args0,self.offset,self.M]
        for _ in args:rule=self.body(rule)
        laws=self.tail(rule)
        assert a==self.close(args,[self.le(self.M,self.limit)],laws)
        weight=lambda i,v:self.bit(self.edge(self.s,i),v)
        return self.counter('row',laws,[self.s],self.M,self.one,weight,
                            extra=[*self.args0,f.K,f.A,f.select.base,*f.args,*self.row_params()])

    def row_params(self):return []

    def pre_kept(self,j):
        x,b,t=self.args0
        u,c,d,y=self.variables(7907,4)
        g=self.add(self.mul(u,self.q),c)
        ordered=self.windows.ordered(j,self.add(self.mul(g,self.q),d),x,y)
        rule=self.imp(ordered,agrees(self,self.cells,x,y,t))
        return self.every(u,self.P,self.every(c,self.q,self.every(d,self.q,self.every(y,self.X,rule))))

    def post_kept(self,j):
        x,b,t=self.args0
        s,d,y,h=self.variables(7913,4)
        ordered=self.other.ordered(j,self.add(self.mul(s,self.q),d),x,y)
        kept=self.cells.select.kept
        alive=self.close([],[kept(x,h,t),self.reading(h,s)],kept(y,h,self.mul(self.q,t)))
        rule=self.imp(ordered,self.every(h,self.cells.N,alive))
        return self.every(s,self.S,self.every(d,self.q,self.every(y,self.X,rule)))

    def conditions_at(self,j):
        value=self.index_graph(self.board.limit,self.M,*self.args0)
        regular=self.every(self.M,self.B,self.imp(value,self.requirements()[3]))
        return [self.pre_kept(j),self.post_kept(j),regular]

    def sample_data(self,word,data):return self.conj(word,self.readable(),data)

    def merges(self):
        j,u=self.variables(7506,2)
        x,b,t=self.args0
        Q=self.cells.Q
        parent=self.place_data(self.inc(j),x,self.mul(self.q,t),b)[2]
        hs=[self.scale(j,t),self.lt(self.mul(b,self.mul(self.q,t)),Q),parent]
        local=self.close([],hs,self.conj(*self.conditions_at(j)))
        data=self.every(t,self.inc(Q),self.every(b,Q,local))
        body=self.sample_data(self.generated(u,x),data)
        row=self.some(x,self.X,self.some(self.offset,self.X,body))
        return self.every(j,self.J,self.every(u,self.P,row))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
