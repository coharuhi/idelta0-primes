"""Reconstruct the exact padding formula without the generator."""
from audit import Syntax
import sys


class Padding:
    def __init__(self,a,n,M,N,offset=None):
        self.a,self.n,self.M,self.N,self.offset=a,n,M,N,offset
        self.m=a.double(n)

    def edge(self,i,h):
        a=self.a
        return a.rel(i if self.offset is None else a.add(self.offset,i),h)

    def inputs(self):
        a,n,m=self.a,self.n,self.m
        i,j,h=a.variables(7630,3)
        row=a.some(h,n,self.edge(i,h))
        same=a.close([],[self.edge(i,h),self.edge(j,h)],a.eq(i,j))
        return [a.lt(a.zero,n),a.le(a.add(self.M,m),a.double(self.N)),a.every(i,m,row),
                a.every(i,m,a.every(j,m,a.every(h,n,same)))]

    def reaches(self,x,y):
        a,n,m=self.a,self.n,self.m
        b,i,h=a.variables(7633,3)
        row=a.eq(x,a.add(a.mul(m,b),i))
        col=a.eq(y,a.add(a.mul(n,b),h))
        return a.some(b,a.inc(x),a.some(i,m,a.some(h,n,a.conj(row,col,self.edge(i,h)))))

    def statement(self):
        a=self.a
        x,_,_,_,y=a.variables(7636,5)
        full=a.every(x,self.M,a.some(y,self.N,self.reaches(x,y)))
        i,j,h=a.variables(7641,3)
        same=a.close([i,j,h],[self.reaches(i,h),self.reaches(j,h)],a.eq(i,j))
        return a.close([self.n,self.M,self.N],self.inputs(),a.both(full,same))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Padding(a,*a.variables(7627,3)).statement()
    print('Total free relation on 2n inputs, disjoint rows, M+2n <= 2N and both padding conclusions confirmed.')
