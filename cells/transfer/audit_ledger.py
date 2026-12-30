"""Audit the new long assignment using the published grammar of predictions."""
from audit_long_tests import MenuSpec, Syntax, expand
from pathlib import Path
import sys


class SliceSpec(MenuSpec):
    def __init__(self,a):
        super().__init__(a)
        self.p=a.sq(a.sq(self.H))
        self.P=a.sq(self.p)
        self.domain=a.mul(self.p,self.P)
        self.width,self.radix=a.variables(7120,2)
        self.row=a.variables(7122,3)
        self.g,self.f=a.variables(7125,2)
        self.tests=a.sq(self.P)
        self.codes=self.V(6409)
        self.base,self.stride=a.variables(6300,2)
        self.steps=self.V(6000)
        self.replacements={self.U:self.domain,self.w:self.width,self.d:self.radix,self.L:self.tests,
                           **dict(zip(self.A,self.row))}
        self.cap=self.special(self.capacity)
        self.hypotheses=list(map(self.special,self.guards[:5]))
        self.in_range=self.special(self.guards[-2])
        self.params=[self.width,self.radix,self.rule,self.testbase]

    def special(self,f):return self.a.change(f,self.replacements)

    def offset(self,h,y):
        a=self.a
        before=a.double(a.mul(self.steps,self.codes))
        slot=a.add(before,a.add(a.mul(h,self.p),y))
        return a.add(self.base,a.mul(self.stride,slot))

    def public(self):
        a=self.a
        h,y=a.variables(7128,2)
        t=self.V(6305)
        x=a.add(a.mul(y,self.P),t)
        o=self.offset(h,y)
        def one(which):
            j=a.add(self.P,t) if which else t
            corr=self.special(self.correct(h,x,which))
            return a.imp(corr,a.rel(a.add(o,j),a.zero))
        body=a.every(t,self.P,a.both(one(False),one(True)))
        return a.every(h,self.cap,a.every(y,self.p,body))

    def comparison(self):
        a=self.a
        x=self.V(7127)
        direct=[self.special(self.direct(self.f,x,flag)) for flag in (False,True)]
        def way(b):
            live=a.imp(a.rel(self.g,x),direct[b])
            miss=a.imp(direct[1-b],a.rel(a.add(self.g,self.P),x))
            return a.every(x,self.domain,a.both(live,miss))
        return a.either(way(0),way(1))

    def outcome(self):
        a=self.a
        h,y,t=self.V(7130),self.V(6815),self.V(6305)
        o=self.offset(h,y)
        x=a.add(a.mul(y,self.P),t)
        hit,miss=a.rel(self.g,x),-a.rel(a.add(self.g,self.P),x)
        q,r=[a.rel(a.add(o,j),a.zero) for j in (t,a.add(self.P,t))]
        def order(v,w):return a.both(a.imp(hit,v),a.imp(miss,w))
        pair=a.either(order(q,r),order(r,q))
        return a.some(h,self.cap,a.every(y,self.p,a.every(t,self.P,pair)))

    def statement(self):
        a=self.a
        params=[self.X,self.H,*self.params,self.steps,self.base,self.stride,self.codes]
        extra=[*[a.lt(t,self.radix) for t in self.row],self.in_range,a.lt(self.f,self.tests),self.comparison()]
        assigned=a.close([self.seed,*self.row,self.f,self.g],extra,self.outcome())
        assert a.bounded[abs(self.outcome())] and a.bounded[abs(self.public())]
        return a.close(params,[*self.hypotheses,self.public()],assigned)


def check(file):
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(file)
    spec=SliceSpec(a)
    assert target==spec.statement(),'wrong slice statement'
    print('Verified both directed test comparisons and one index for all slices.')


if __name__=='__main__':check(Path(sys.argv[1]))
