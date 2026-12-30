"""Audit the bounded numbering relation in both directions."""
from audit_branches import Branches,Audit as Previous
import sys


class Enumeration:
    def __init__(self,a,rows,graph=None):
        self.a,self.rows,self.graph=a,rows,graph
        self.K,self.q,self.N=rows.K,rows.q,rows.N
        self.limit=a.mul(self.K,self.q)

    def index(self,c,i):return self.a.add(self.a.mul(self.K,c),i)

    def occupied(self,p):
        a=self.a
        c,i=a.variables(8035,2)
        data=a.both(a.eq(p,self.index(c,i)),self.rows.active(c,i))
        return a.some(c,self.q,a.some(i,self.K,data))

    def entry(self,k,c,i,h):
        a,f=self.a,self.rows
        rank=self.graph(self.index(c,i),k,f.x,f.b,f.t)
        return a.conj(a.lt(k,a.B),rank,f.picked(c,i,h))

    def properties(self):
        a=self.a
        M,=a.variables(8061,1)
        k,_,c,i,h=a.variables(8044,5)
        entry=self.entry(k,c,i,h)
        total=a.every(k,M,a.some(c,self.q,a.some(i,self.K,a.some(h,self.N,entry))))
        c,i,h,k=a.variables(8049,4)
        hit=a.some(k,M,self.entry(k,c,i,h))
        full=a.imp(self.rows.picked(c,i,h),hit)
        complete=a.every(c,self.q,a.every(i,self.K,a.every(h,self.N,full)))
        k,c,i,h,v,d,j,g=a.variables(8053,8)
        args=[(k,M),(c,self.q),(i,self.K),(h,self.N),(v,M),(d,self.q),(j,self.K),(g,self.N)]
        yes=a.imp(a.eq(k,v),a.conj(a.eq(c,d),a.eq(i,j),a.eq(h,g)))
        no=a.imp(a.eq(h,g),a.eq(k,v))
        both=a.close([],[self.entry(k,c,i,h),self.entry(v,d,j,g)],a.both(yes,no))
        for z,n in reversed(args):both=a.every(z,n,both)
        f=self.rows
        val=self.graph(self.limit,M,f.x,f.b,f.t)
        data=a.conj(a.le(M,a.limit),total,complete,both)
        return a.every(M,a.B,a.imp(val,data))


def read_count(a,cell,laws):
    x,b,t=a.variables(8062,3)
    board=Enumeration(a,Branches(a,cell,x,b,t))
    weight=lambda p,v:a.bit(board.occupied(p),v)
    return a.counter('occupied child positions',laws,[x,b,t],board.limit,a.one,weight,
                     extra=[cell.K,cell.A,cell.select.base,*cell.args])


class Audit(Previous):
    def inputs(self):return [self.le(self.K,self.H)]

    def claim(self,part):
        first,second,rest=self.unpair(part,3)
        self.cell.read_count(first)
        graph=read_count(self,self.cell,second)
        board=Enumeration(self,self.rows,graph)
        assert rest==self.close([self.x,self.b,self.t],self.frame(),board.properties())
        print('Every representative has an entry and every entry identifies a unique representative.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
