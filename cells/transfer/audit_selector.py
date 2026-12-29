"""Reconstruct the digit address, the public test and every slot obligation."""
from audit_slices import Slices
import sys


class Catalog:
    def __init__(self):
        super().__init__()
        self.valbase,=self.variables(6400,1)
        self.codes,=self.variables(6409,1)
        self.length=self.inc(self.r)

    def inputs(self):return [self.le(self.double(self.one),self.p),self.le(self.sq(self.length),self.H)]
    def parameters(self):
        return [self.steps,self.err,self.mark,self.long_mark,self.base,self.stride,self.r,self.valbase,self.codes]

    def read_slot(self,c,j,d):
        a,b,k=self.variables(240,3)
        w,l,_,r=self.variables(280,4)
        q,t=self.variables(44,2)
        inc,add,mul,eq,lt=self.inc,self.add,self.mul,self.eq,self.lt
        both,ex,each,imp=self.both,self.some,self.every,self.imp
        def at(n):
            even=ex(k,inc(a),eq(self.double(k),a))
            good=imp(eq(mul(a,b),n),imp(lt(self.one,a),even))
            dy=both(lt(self.zero,n),each(a,inc(n),each(b,inc(n),good)))
            digits=ex(l,inc(n),eq(w,add(mul(self.m,l),j)))
            power=eq(add(n,w),add(self.one,mul(self.B,w)))
            return both(dy,ex(w,inc(n),both(power,digits)))
        digit=add(mul(self.B,q),d)
        bounds=both(self.le(mul(t,digit),c),lt(c,mul(t,inc(digit))))
        return ex(t,inc(self.X),both(both(at(t),each(r,t,-at(r))),ex(q,inc(c),bounds)))

    def join(self,x,y):return self.add(self.mul(self.p,x),y)
    def value_address(self,o):return self.add(self.valbase,self.mul(o,self.inc(self.p)))
    def target(self,o,v):return self.rel(self.value_address(o),v)
    def value(self,o,v,s,z):
        return self.rel(self.add(self.inc(self.value_address(o)),s),self.join(v,z))

    def trial(self,score,o,s,z,v):
        x,=self.variables(6201,1)
        ge=self.le(self.add(self.P,self.err),x)
        good=self.some(x,self.B,self.both(score(self.n,x,o,v),ge))
        return self.conj(self.lt(self.zero,v),self.value(o,v,s,z),good)

    def determined(self,score,o,s,z):
        u,v=self.variables(6411,2)
        test=lambda x:self.trial(score,o,s,z,x)
        only=self.every(v,self.codes,self.imp(test(v),self.eq(v,u)))
        return self.some(u,self.codes,self.conj(self.target(o,u),test(u),only))

    def link(self,o):
        u,t,s,z,v=self.variables(6413,5)
        cmp=self.every(t,self.n,self.imp(self.cell(o,t,self.zero),self.cell(o,t,u)))
        conditions=[self.lt(self.zero,v),self.value(o,v,s,z),-self.eq(v,u)]
        same=self.every(v,self.codes,self.close([],conditions,self.root(o,v,s)))
        values=self.every(s,self.p,self.some(z,self.p,self.both(self.value(o,u,s,z),same)))
        return self.some(u,self.codes,self.conj(self.lt(self.zero,u),self.target(o,u),cmp,values))

    def value_links(self):
        i,g,k,y=self.variables(6418,4)
        test=lambda side:self.link(self.short_offset(i,g,side))
        both=self.imp(self.seen(self.inc(i),g),self.both(test(False),test(True)))
        brief=self.every(i,self.steps,self.every(g,self.codes,both))
        term=self.every(y,self.p,self.link(self.long_offset(k,y)))
        full=self.every(k,self.codes,self.imp(self.rel(self.long_mark,k),term))
        return [brief,full]

    def item(self,score,count,k,c,i):
        y,s,z=self.variables(6431,3)
        x,=self.variables(6438,1)
        word=self.eq(x,self.join(self.join(y,s),z))
        only=self.determined(score,self.long_offset(k,y),s,z)
        pred=self.conj(word,self.lt(i,self.B),count(y,i,k),only)
        req=self.some(y,self.p,self.some(s,self.p,self.some(z,self.p,pred)))
        return self.some(x,self.B,self.both(self.read_slot(c,self.inc(i),x),req))

    def record(self,score,count,k):
        i,c=self.variables(6435,2)
        rows=self.every(i,self.length,self.item(score,count,k,c,i))
        return self.some(c,self.mul(self.B,self.X),self.both(self.read_slot(c,self.zero,self.zero),rows))

    def brief_record(self,score,o):
        c,s,z=self.variables(6442,3)
        got=self.both(self.eq(c,self.join(s,z)),self.determined(score,o,s,z))
        return self.some(c,self.P,self.some(s,self.p,self.some(z,self.p,got)))

    def collected(self,score,count):
        i,g,k=self.variables(6447,3)
        test=lambda side:self.brief_record(score,self.short_offset(i,g,side))
        got=self.both(self.seen(self.inc(i),g),self.either(test(False),test(True)))
        short=self.some(i,self.steps,self.some(g,self.codes,got))
        long=self.some(k,self.codes,self.both(self.rel(self.long_mark,k),self.record(score,count,k)))
        return self.either(short,long)

    def counters(self,part):
        a,b,rest=self.unpair(part,3)
        score=self.scores(a)
        count=self.count(b,score)
        return score,count,rest

    def claim(self,part):
        score,count,rest=self.counters(part)
        inputs=[*self.value_links(),self.outcomes(score,count)]
        assert rest==self.close([],inputs,self.collected(score,count))
        assert self.bounded[abs(rest)]
        print('Candidate rule, rank witnesses and packed descriptions confirmed')


class Audit(Catalog,Slices):pass


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
