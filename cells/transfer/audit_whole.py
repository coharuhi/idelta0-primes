"""Reconstruct the two tested readers, their first missed edits, output
compatibility and the exact allowance for the control and advice digits.
"""
from audit_recover import Audit as Columns
from audit_packing import HERE
import sys


class Reader:
    def __init__(self,a,big):
        self.a=a
        self.big=big
        self.N,self.L,self.b,self.out=a.variables(6550 if big else 6554,4)
        self.i,=a.variables(6558,1)
        self.top=a.inc(self.L)
        self.unit=a.mul(a.B,a.X) if big else a.P
        self.U=a.codes
        self.bound=self.U if big else a.double(self.U)

    def args(self):return [self.N,self.L,self.b,self.out]

    def dy(self,x):
        a=self.a
        y,z,k=a.variables(240,3)
        even=a.some(k,a.inc(y),a.eq(a.double(k),y))
        divides=a.imp(a.eq(a.mul(y,z),x),a.imp(a.lt(a.one,y),even))
        return a.both(a.lt(a.zero,x),a.every(y,a.inc(x),a.every(z,a.inc(x),divides)))

    def numeric(self):
        a=self.a
        f=a.read(HERE.parent/'Two-ranks/proofs/reader/statement.goal')
        for _ in range(3):f=a.body(f)
        for _ in range(4):f=a.tail(f)
        pattern=-a.nodes[f][1]
        x,=a.variables(400,1)
        y,=a.variables(508,1)
        a.log(a.read(HERE.parent/'Two-ranks/proofs/log_total_full.goal'),a.change(pattern,{x:a.X,y:a.H}))
        log=a.change(pattern,{x:self.N,y:self.b})
        return [a.lt(a.one,self.N),a.lt(a.one,self.L),self.dy(self.L),self.dy(self.N),log,a.lt(self.b,self.L)]

    def project(self,h,j,v,x):
        a=self.a
        if self.big:h=a.add(a.mul(h,a.cols),j)
        return a.rel(a.add(self.out,a.mul(h,self.U),v),x)

    def test(self,h,k,c,x):
        a=self.a
        j,v=a.variables(6560,2)
        if self.big:
            atom=a.answer(self.score,k,c,j,v)
            test=a.some(v,self.U,a.both(atom,self.project(h,j,v,x)))
            return a.every(j,a.cols,test)
        loc=a.add(a.double(a.mul(self.i,self.U)),k)
        offset=a.add(a.base,a.mul(a.stride,loc))
        atom=a.single(self.score,offset,c,v)
        return a.some(v,self.U,a.both(atom,self.project(h,None,v,x)))

    def raw(self,z,w):
        a=self.a
        h,k,c,u,x=a.variables(6562,5)
        code=a.add(a.mul(self.unit,k),c)
        addr=a.eq(u,a.add(a.mul(self.N,h),code))
        hit=a.conj(addr,a.lt(code,self.N),self.test(h,k,c,x))
        row=a.some(h,self.top,a.some(k,self.bound,a.some(c,self.unit,hit)))
        return a.some(u,a.inc(z),a.some(x,a.inc(w),a.conj(a.eq(u,z),a.eq(x,w),row)))

    def slot(self,c,h,x):
        a=self.a
        w,=a.variables(6567,1)
        addr=a.add(a.mul(h,self.N),c)
        only=a.every(w,self.N,a.imp(self.raw(addr,w),a.eq(x,w)))
        return a.both(self.raw(addr,x),only)

    def missing(self,c,h,x):
        a=self.a
        z,j,w=a.variables(406,3)
        step=a.imp(self.slot(c,j,w),self.slot(z,j,w))
        keep=a.every(j,h,a.imp(self.dy(j),a.every(w,self.N,step)))
        return -a.some(z,self.N,a.both(self.slot(z,h,x),keep))

    def picked(self,c,h,x):
        a=self.a
        v,j,y=a.variables(402,3)
        def can(u,t):return a.both(self.dy(t),a.some(y,self.N,self.missing(u,t,y)))
        no_c=-a.some(v,c,a.some(j,self.top,can(v,j)))
        no_h=-a.some(j,h,can(c,j))
        no_x=-a.some(y,x,self.missing(c,h,y))
        return a.conj(self.dy(h),self.missing(c,h,x),no_c,no_h,no_x)

    def separated(self):
        a=self.a
        h,x,z,j,v=a.variables(6590,5)
        each=a.every
        if not self.big:
            rule=a.close([],[self.project(h,None,v,x),self.project(h,None,v,z)],a.eq(x,z))
            return each(h,self.top,each(v,self.U,each(x,self.N,each(z,self.N,rule))))
        apart=each(v,self.U,a.imp(self.project(h,j,v,x),-self.project(h,j,v,z)))
        rule=a.close([],[self.dy(h),-a.eq(x,z)],a.some(j,a.cols,apart))
        return each(h,self.top,each(x,self.N,each(z,self.N,rule)))

    def required(self,o,h,x):
        a=self.a
        j,v=a.variables(6595,2)
        if self.big:
            ok=a.imp(a.desired(j,v),self.project(h,j,v,x))
            return a.every(j,a.cols,a.every(v,self.U,ok))
        return a.every(v,self.U,a.imp(a.target(o,v),self.project(h,None,v,x)))

    def aligned(self,o):
        a=self.a
        c,h,x,j,w=a.variables(6597,5)
        step=a.imp(self.slot(c,j,w),self.required(o,j,w))
        past=a.every(j,h,a.imp(self.dy(j),a.every(w,self.N,step)))
        rule=a.imp(self.picked(c,h,x),a.both(self.required(o,h,x),past))
        return a.every(c,self.N,a.every(h,self.top,a.every(x,self.N,rule)))

    def needs(self,score):
        self.score=score
        a=self.a
        g,=a.variables(6602,1)
        def room(k):return a.le(a.mul(self.unit,a.inc(k)),self.N)
        if self.big:
            cap=a.every(g,self.U,a.imp(a.rel(a.long_mark,g),room(g)))
            return [self.separated(),cap,self.aligned(None)]
        def side(b):
            q=a.inc(a.double(g)) if b else a.double(g)
            return a.both(room(q),self.aligned(a.short_offset(self.i,g,b)))
        marked=a.imp(a.seen(a.inc(self.i),g),a.both(side(False),side(True)))
        return [self.separated(),a.every(self.i,a.steps,a.every(g,self.U,marked))]


class Words:
    def __init__(self):
        super().__init__()
        self.big=Reader(self,True)
        self.little=Reader(self,False)

    def parameters(self):return [*super().parameters(),*self.big.args(),*self.little.args()]
    def inputs(self):return [*super().inputs(),*self.big.numeric(),*self.little.numeric()]
    def word_inputs(self,score):return [*self.big.needs(score),*self.little.needs(score)]


class Audit(Words,Columns):
    def claim(self,part):
        first,rest=self.pair(part)
        score=self.scores(first)
        assert rest==self.close([],self.word_inputs(score),-self.restore(score))
        assert self.bounded[abs(rest)]
        print('Two guarded readers, least edits, control bounds and word projections confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
