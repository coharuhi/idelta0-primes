"""Independent statement audit for the prediction and isolation conclusion."""
from audit_freed import Choice
import sys


class Slices(Choice):
    def __init__(self):
        super().__init__()
        self.d,=self.variables(6101,1)
        self.base,self.stride,self.r=self.variables(6300,3)
        self.n=self.double(self.P)

    def inputs(self):
        return [self.le(self.double(self.one),self.p),self.le(self.d,self.p),
                self.lt(self.double(self.mul(self.p,self.P,self.d)),self.sq(self.err)),
                self.le(self.mul(self.p,self.r),self.err)]

    def parameters(self):
        return [self.steps,self.err,self.mark,self.long_mark,self.d,self.base,self.stride,self.r]

    def short_offset(self,i,g,second):
        loc=self.double(self.add(self.mul(i,self.codes),g))
        return self.add(self.base,self.mul(self.stride,self.inc(loc) if second else loc))

    def long_offset(self,k,y):
        loc=self.add(self.double(self.mul(self.steps,self.codes)),self.add(self.mul(k,self.p),y))
        return self.add(self.base,self.mul(self.stride,loc))

    def labels(self,offset,n,length,pred):
        r,u,s=self.variables(4600,3)
        tag=lambda x:self.rel(self.add(offset,x),u)
        fresh=self.both(tag(s),-self.some(r,s,tag(r)))
        return self.every(s,length,self.imp(pred(s),self.some(u,n,fresh)))

    def cell(self,o,t,v):return self.rel(self.add(o,t),v)
    def root(self,o,v,s):return self.rel(self.add(o,self.n,s),v)

    def ledger(self,l,r,start,o):
        p,n,X=self.p,self.n,self.codes
        v,w=self.variables(6208,2)
        add,mul,imp=self.add,self.mul,self.imp
        space=lambda a:add(o,n,p,mul(a,p))
        reps=self.labels(space(v),self.d,p,lambda s:self.root(o,v,s))
        def same(t):
            x,y=self.cell(o,t,v),self.cell(o,t,w)
            return self.both(imp(x,y),imp(y,x))
        pair_space=add(space(X),mul(add(mul(v,X),w),n))
        upper=self.labels(pair_space,add(self.P,mul(p,self.d)),n,same)
        s,=self.variables(6225,1)
        active=lambda a:self.some(s,p,self.root(o,a,s))
        gate=self.close([],[active(v),active(w),-self.eq(v,w)],upper)
        t,=self.variables(6305,1)
        x,y=self.rel(l,add(start,t)),-self.rel(r,add(start,t))
        z,h=self.cell(o,t,self.zero),self.cell(o,add(self.P,t),self.zero)
        link=lambda a,b:self.both(imp(x,a),imp(y,b))
        pred=self.every(t,self.P,self.either(link(z,h),link(h,z)))
        return self.conj(self.every(v,X,reps),self.every(v,X,self.every(w,X,gate)),pred)

    def tables(self):
        i,g,k,y=self.variables(6306,4)
        add,inc=self.add,self.inc
        two=self.double(self.one)
        left=self.ledger(g,add(g,two),self.zero,self.short_offset(i,g,False))
        right=self.ledger(add(inc(g),two),inc(g),self.zero,self.short_offset(i,g,True))
        test=self.imp(self.seen(inc(i),g),self.both(left,right))
        short=self.every(i,self.steps,self.every(g,self.codes,test))
        each=self.ledger(k,add(k,self.P),self.mul(y,self.P),self.long_offset(k,y))
        long=self.every(k,self.codes,self.imp(self.rel(self.long_mark,k),self.every(y,self.p,each)))
        return [short,long]

    def scores(self,b):
        o,=self.variables(6100,1)
        v,=self.variables(6200,1)
        return self.counter('prediction score',b,[o,v],self.n,self.one,
                            lambda x,t:self.bit(self.cell(o,x,v),t))

    def recognized(self,score,o):
        def good(v,binder):
            x,=self.variables(binder,1)
            le=self.le(self.add(self.P,self.err),x)
            return self.some(x,self.B,self.both(score(self.n,x,o,v),le))
        v,_,s=self.variables(6202,3)
        other=self.both(good(v,6201),self.root(o,v,s))
        point=self.some(s,self.p,self.every(v,self.codes,-other))
        return self.both(good(self.zero,6304),point)

    def count(self,b,score):
        k,=self.variables(6303,1)
        return self.counter('certified slices',b,[k],self.p,self.one,
                            lambda y,t:self.bit(self.recognized(score,self.long_offset(k,y)),t))

    def outcomes(self,score,valid):
        x,i,g,k=self.variables(6352,4)
        result=lambda side:self.recognized(score,self.short_offset(i,g,side))
        either=self.either(result(False),result(True))
        tagged=self.both(self.seen(self.inc(i),g),either)
        short=self.some(i,self.steps,self.some(g,self.codes,tagged))
        many=self.some(x,self.B,self.both(valid(self.p,x,k),self.lt(self.r,x)))
        long=self.some(k,self.codes,self.both(self.rel(self.long_mark,k),many))
        return self.either(short,long)

    def claim(self,part):
        a,b,c,rest=self.unpair(part,4)
        tests=self.raw(a)
        score=self.scores(b)
        count=self.count(c,score)
        expected=self.close([],[*self.tables(),self.failures(tests)],self.outcomes(score,count))
        assert rest==expected and self.bounded[abs(rest)]
        print('Prediction, correctness and isolation conditions confirmed for both domains')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Slices().check(sys.argv[1])
