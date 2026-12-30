"""Audit the bounded test menu starting from the checked row-pair formulas.
No proof generators or proof files are read.
"""
from pathlib import Path
from functools import cache
import sys
from audit import Syntax, expand
from audit_neighbours import audit as row_audit

HERE=Path(__file__).resolve().parent


class MenuSpec:
    def __init__(self,a):
        self.a=a
        self.V=lambda n:a.variables(n,1)[0]
        self.X,self.H,self.U,self.w,self.d=a.variables(1900,5)
        self.A=a.variables(1905,3)
        self.seed,self.rule,self.testbase,self.L=a.variables(7100,4)
        self.two=a.double(a.one)
        self.bound=a.sq(a.sq(self.X))
        self.capacity=a.mul(self.two,a.mul(self.L,a.mul(self.H,self.bound)))
        guards,real,self.total,self.word,actual,flipped=row_audit(
            HERE/'row_pair/statement.goal',pair=True,syntax=a)
        self.guards=guards+[a.lt(a.zero,self.L)]
        self.parameters=[self.X,self.H,self.U,self.w,self.d,*self.A,
                         self.seed,self.rule,self.testbase,self.L]

        @cache
        def addresses(f):
            if f<0:return -addresses(-f)
            op,*v=a.nodes[f]
            if op=='R':
                t,z=v
                if t==self.w:return a.rel(self.rule,z)
                assert t==self.V(1915)
                return a.rel(a.add(self.seed,t),z)
            if op=='v':return f
            return a.mk(op,*map(addresses,v))
        self.real=addresses(real)
        self.graphs=[addresses(actual),addresses(flipped)]
        self.audit_public()

    def index(self,A):
        a,d=self.a,self.d
        return a.add(A[0],a.mul(d,a.add(A[1],a.mul(d,A[2]))))

    def key(self,A,c,f,e):
        a=self.a
        address=a.add(a.mul(self.H,c),self.index(A))
        test=a.add(a.mul(self.L,address),f)
        return a.add(a.mul(self.two,test),e)

    def hit(self,f,word):
        a=self.a
        z=self.V(7104)
        return a.some(z,self.X,a.both(word,a.rel(a.add(self.testbase,f),z)))

    def direct(self,f,x,swap):
        a=self.a
        word=a.change(self.graphs[swap],{self.V(2011):x,self.V(2013):self.V(7104)})
        return self.hit(f,word)

    def ask(self,h,x,second):
        a=self.a
        B=a.variables(7105,3)
        c,f,e,k=a.variables(7108,4)
        subst=dict(zip([*self.A,*a.variables(2010,4)],[*B,c,x,k,self.V(7104)]))
        out=self.hit(f,a.change(self.word,subst))
        choice=a.eq(a.add(e,k),a.one) if second else a.eq(e,k)
        ok=a.conj(a.lt(self.index(B),self.H),a.eq(self.key(B,c,f,e),h),choice,out)
        for t,n in reversed([*( (v,self.d) for v in B ),(c,self.bound),(f,self.L),(e,self.two),(k,self.two)]):
            ok=a.some(t,n,ok)
        return ok

    def audit_public(self):
        # Use a fresh abstract key. A particular key may depend on the seed.
        a=self.a
        h,x=a.variables(7116,2)
        for second in (False,True):
            pred=self.ask(h,x,second)
            assert a.bounded[abs(pred)]
            assert a.free[abs(pred)]=={1900,1901,1902,1903,1904,7102,7103,7116,7117}
            seen=set()
            atoms=set()
            todo=[pred]
            while todo:
                j=abs(todo.pop())
                if j in seen:continue
                seen.add(j)
                op,*children=a.nodes[j]
                if op=='R':atoms.add(j)
                if op!='v':todo.extend(children)
            assert atoms=={a.rel(a.add(self.testbase,self.V(7109)),self.V(7104))}

    def correct(self,h,x,second):
        a=self.a
        value=self.ask(h,x,second)
        prediction=value if second else -value
        beta=a.rel(self.rule,x)
        return a.both(a.imp(prediction,beta),a.imp(beta,prediction))

    def compare(self,c,f,x,swap):
        a=self.a
        h=self.key(self.A,c,f,a.one if swap else a.zero)
        yes=self.direct(f,x,swap)
        no=-self.direct(f,x,not swap)
        def pair(b):
            return a.both(a.imp(yes,self.correct(h,x,b)),a.imp(no,self.correct(h,x,not b)))
        return a.either(pair(False),pair(True))

    def selection(self):
        a=self.a
        c,f,x=a.variables(7112,3)
        room=[a.lt(self.key(self.A,c,f,b),self.capacity) for b in (a.zero,a.one)]
        tests=a.both(self.compare(c,f,x,False),self.compare(c,f,x,True))
        return a.some(c,self.bound,a.every(f,self.L,a.conj(*room,a.every(x,self.U,tests))))

    def statement(self):
        a=self.a
        core=a.conj(self.real,self.total,self.selection())
        assert a.bounded[abs(core)]
        return a.close(self.parameters,self.guards,core)


def check(file):
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(file)
    spec=MenuSpec(a)
    assert target==spec.statement(),'wrong test menu'
    print('Verified common code, both orientations, exact key bounds and prediction polarities.')
    print('Expanded goal:',(len(expand(file))-4)//2,'symbols')


if __name__=='__main__':check(Path(sys.argv[1]))
