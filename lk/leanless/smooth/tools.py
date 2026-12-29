"""Arithmetic helpers for emitting one-sided LK. The checker only sees plain text."""
from common import *
from leanless.tiny import vs,some,every,many,ors,decide
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import inst as specialize
import reuse,os,sys,resource
from pathlib import Path
from functools import cache

ROOT=Path(os.environ.get('WPHP_WORK','certs/smooth'))
ROOT.mkdir(exist_ok=True,parents=True)
sys.setrecursionlimit(100000)


def path(name):
    return str(ROOT/(name+'.lk'))


def start(name):
    setup(path(name))
    W.subst_lemma=cache(W.subst_lemma)
    P.init()


def finish(th):
    W.finish(th)
    stats('closed')


def stats(label):
    print(label,W.total_lines,'inferences,',len(W.expr)-1,'expressions,',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,'MiB',flush=True)


def open_n(th,n):
    facts=[]
    for _ in range(n):
        facts.append(hyp(-W.expr[th.f][1]))
        th=use(th,facts[-1])
    return facts,th


def close(xs,ps,th):
    return gens(xs,intros([v.f if isinstance(v,Fact) else v for v in ps],th))


def given(fs):return list(map(hyp,fs))


def by(th,*fs):return apply(th,*map(hyp,fs))


def product(a,b):
    return L(pa(9,D.data(a)[1]),D.mul_l(a,b))


def under(a):return D.bounded_succ(a)


def one_le(p):return use(pa(7,D.data(p)[1]),p)


def lt0(p):
    t,x=D.data(p)
    return D.discard(t,x,p)



def eq0(t):
    return trans(pa(3,W.Z,t),pa(1,t))


def eq1(t):
    return trans(pa(12,W.O,t),pa(10,t))


def mul0(t):
    return trans(pa(12,W.Z,t),pa(9,t))


def peel(p,xs,n,fn):
    return wrap_ex(p,xs,lambda *facts:fn(*facts[:-1],*split(facts[-1],n)))


def put(target,pairs,body):
    if not pairs:return check(target,body)
    (x,lx),*tail=pairs
    op,t,f=W.expr[target]
    assert op=='E' and target>0
    inner=W.expr[abs(W.sub(f,t,x))]
    return give(target,x,lx,put(-inner[2],tail,body))


def parts(p,terms):
    for k in terms:p=proj(p,k)
    return p


def check(f,p):
    if p.f!=f:
        def cf(i,j):
            m,n=W.expr[abs(i)],W.expr[abs(j)]
            if i*j>0 and m[0]==n[0] and m[0]!='v':
                for a,b in zip(m[1:],n[1:]):
                    if a!=b:return cf(a,b)
            return show(i,6),show(j,6)
        raise ValueError('mismatch',cf(f,p.f),show(f,5),show(p.f,5))
    return p


class Tape:
    """A rank tape with height h, base b, address bound u and predecessor r."""
    def __init__(self,pars,source=None):
        self.pars=pars
        self.h,self.b,self.u,self.r=pars
        self.size=mul(self.b,self.u)
        if source is None:source=reuse.copy('curves/tape')
        self.assumptions,obj=open_n(at(source,*pars),4)
        self.seed,self.update,self.unique,self.total=split(obj,4)
        core=self.total.f
        for _ in range(2):
            core=W.expr[-core][2]
            core=W.expr[-core][2]
        self.core=-W.expr[-W.expr[core][2]][2]
        self.width=proj(self.assumptions[2],0)
        self.one=H(flip(self.assumptions[1]),L(trans(pa(3,W.Z,W.O),pa(1,W.O)),add_lt(le_lt(pa(5,self.h),self.assumptions[0]),W.O)))

    def read(self,s,i,t):
        z=W.sub(self.core,V(8),s)
        z=W.sub(z,V(9),i)
        return W.sub(z,V(5),t)

    def same(self,ls,li,lx,ly,a,b):
        args=[ls,li,lx,ly]
        return apply(many(self.unique,*[(D.data(j)[0],j) for j in args]),a,b)

    def at(self,ls,li):
        return law(self.total,D.data(ls)[0],ls,D.data(li)[0],li)

    def store(self,ls,li,lx):
        return law(self.update,D.data(li)[0],li,D.data(ls)[0],ls,D.data(lx)[0],lx)

    def first(self,lx):
        return inst(self.seed,D.data(lx)[0],lx)

    def carry(self,keep,li,lx,p):
        return law(keep,D.data(li)[0],li,D.data(lx)[0],lx,p)

    def comprehension(self,L,limit,predicate,exists,off,empty=None):
        """For each k<L a value a<b with predicate(k,a) gives a single tape.
        The k-th requested value goes into slot k+1. Slot zero is zero.
        exists(i,li,x,fn) must call fn(lx,data) under an existential.
        """
        i,k,s,t,a,x=vs(off,6)
        def entry(s,k):return Bex(a,self.b,AND(self.read(s,suc(k),a),predicate(k,a)))
        def claim(i):
            return Bex(s,self.size,AND(self.read(s,W.Z,W.Z),Ball(k,i,entry(s,k))))
        def inv(i):return IF(LE(i,L),claim(i))
        def init(ls,g):
            low=intro_all([(k,W.Z)],absurd(hyp(LT(k,W.Z)),pa(5,k),entry(s,k)))
            return give(claim(W.Z),s,ls,pair(g,low))
        first=intro(LE(W.Z,L),get(self.first(self.width),s,init))
        step=hyp(LE(suc(i),L))
        li=lt_le(at(D.gt,i),step)
        def previous(ls,old):
            z,base=split(old)
            def have(lx,p):
                def store(lt,data):
                    b,keep=split(data)
                    head=self.carry(keep,at(D.zgt,i),self.width,z)
                    end=give(entry(t,i),x,lx,pair(b,p))
                    def copied(la,f):
                        seen,test=split(f)
                        keepa=self.carry(keep,add_lt(hyp(LT(k,i)),W.O),la,seen)
                        return give(entry(t,k),a,la,pair(keepa,test))
                    row=get(inst(base,k,hyp(LT(k,i))),a,copied)
                    last=rw(flip(hyp(EQ(k,i))),lambda j:entry(t,j),end)
                    tr=intro_all([(k,suc(i))],cases(law(D.last,k,i,hyp(LT(k,suc(i)))),row,last))
                    return give(claim(suc(i)),t,lt,pair(head,tr))
                return get(self.store(ls,lt_le(li,limit),lx),t,store)
            return exists(i,li,x,have)
        move=intro(step.f,get(use(hyp(inv(i)),weak_lt(li)),s,previous))
        return law(induction(i,inv(i),first,move),L,pa(15,L))
