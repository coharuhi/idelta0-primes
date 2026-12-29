"""Audit the bounded column reader. No reference markers occur in answer()."""
from audit_selector import Audit as Catalog
import sys


class Columns:
    def __init__(self):
        super().__init__()
        self.cols,self.intended,self.fit_base,self.label_base=self.variables(6480,4)

    def geometry(self):return [self.cols,self.intended,self.fit_base,self.label_base]
    def desired(self,j,a):return self.rel(self.add(self.intended,j),a)
    def column(self,j,a):return self.add(self.mul(j,self.codes),a)

    def fit(self,j,a,y,u):
        return self.rel(self.add(self.fit_base,self.mul(self.column(j,a),self.p),y),u)

    def constraints(self):
        k,j,a,y,u,w=self.variables(6484,6)
        U=self.codes
        col=self.every(j,self.cols,self.some(a,U,self.desired(j,a)))
        t=self.target(self.long_offset(k,y),u)
        fixed=self.close([],[self.rel(self.long_mark,k),self.desired(j,a),t],self.fit(j,a,y,u))
        each=self.every
        linked=each(k,U,each(j,self.cols,each(a,U,each(y,self.p,each(u,U,fixed)))))
        offset=self.add(self.label_base,self.mul(self.column(self.column(j,a),w),self.p))
        i,x=self.variables(4600,2)
        label=lambda v:self.rel(self.add(offset,v),x)
        fresh=self.some(x,self.r,self.both(label(y),-self.some(i,y,label(i))))
        cap=self.close([],[-self.eq(a,w),self.fit(j,a,y,u),self.fit(j,w,y,u)],fresh)
        return [col,linked,each(j,self.cols,each(a,U,each(w,U,each(y,self.p,each(u,U,cap)))))]

    def single(self,score,o,c,u):
        s,z=self.variables(6490,2)
        ok=self.both(self.eq(c,self.join(s,z)),self.trial(score,o,s,z,u))
        return self.some(s,self.p,self.some(z,self.p,ok))

    def short_read(self,score,o):
        c,u,v=self.variables(6492,3)
        ok=lambda x:self.single(score,o,c,x)
        only=self.every(v,self.codes,self.imp(ok(v),self.eq(v,u)))
        body=self.conj(self.target(o,u),ok(u),only)
        return self.some(c,self.P,self.some(u,self.codes,body))

    def answer(self,score,k,c,j,w):
        i,y,s,z,u=self.variables(6495,5)
        hit=self.read_slot(c,self.inc(i),self.join(self.join(y,s),z))
        test=self.trial(score,self.long_offset(k,y),s,z,u)
        row=self.some(u,self.codes,self.conj(hit,test,self.fit(j,w,y,u)))
        for v in [z,s,y]:row=self.some(v,self.p,row)
        return self.every(i,self.length,row)

    def long_read(self,score,k):
        c,j,a,w=self.variables(6500,4)
        ok=lambda x:self.answer(score,k,c,j,x)
        only=self.every(w,self.codes,self.imp(ok(w),self.eq(w,a)))
        got=self.conj(self.desired(j,a),ok(a),only)
        return self.some(c,self.mul(self.B,self.X),self.every(j,self.cols,self.some(a,self.codes,got)))

    def restore(self,score):
        i,g,k=self.variables(6504,3)
        either=lambda side:self.short_read(score,self.short_offset(i,g,side))
        valid=self.both(self.seen(self.inc(i),g),self.either(either(False),either(True)))
        one=self.some(i,self.steps,self.some(g,self.codes,valid))
        two=self.some(k,self.codes,self.both(self.rel(self.long_mark,k),self.long_read(score,k)))
        return self.either(one,two)


class Audit(Columns,Catalog):
    def parameters(self):return [*super().parameters(),*self.geometry()]

    def claim(self,part):
        score,count,rest=self.counters(part)
        inputs=[*self.constraints(),self.collected(score,count)]
        assert rest==self.close([],inputs,self.restore(score))
        assert self.bounded[abs(rest)]
        print('Column consistency, separation and recovery of all columns confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
