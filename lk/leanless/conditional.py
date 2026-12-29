"""Use the arithmetic prime reduction with a local, explicitly stated space bound."""
from common import *
import amplify as amp
from scale_full import Layer,Ground
import polynomial as P
import inst as specialize
import emit_lk
import sys
from pathlib import Path


def vs(i,n):
    return [V(j) for j in range(i,i+n)]


def parameters():
    return [*vs(80,4),V(97),V(85),V(86)]


def opened(th,n):
    facts=[]
    for _ in range(n):
        facts.append(hyp(-W.expr[th.f][1]))
        th=use(th,facts[-1])
    return facts,th


def lift_ratio():
    # The eightfold product maps m^8 to b^8. Only need space at that number of holes.
    path='certs/narrow/lift.lk'
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    levels=[Ground(3700,3701)]
    for i in range(3):
        levels.append(Layer(levels[-1],list(range(3702+4*i,3706+4*i))))
    last=levels[-1]
    core=specialize.copy('narrow/tiny',last.read)
    m,b=last.m,last.b
    space,wphp=opened(at(core,*parameters(),b),12)
    assert space[-1].f==LE(b,V(97))
    x,z,y=vs(142,3)
    pb,slack,cover=map(hyp,[LT(W.Z,b),amp.ratio(W.O,m,b),amp.total(m,b,last.read)])
    le=P.adjust(slack,twice(b),m)
    hit=inst(cover,x,lt_le(hyp(LT(x,twice(b))),le))
    few=use(wphp,intro_all([(x,twice(b))],hit))
    def widen(lx,lz,ly,body):
        return intro_exists(amp.collision(m,b,last.read),[(x,lt_le(lx,le)),(z,lt_le(lz,le)),(y,ly)],body)
    pr=intros([pb.f,slack.f,cover.f],wrap_ex(few,[x,z,y],widen))
    d=W.O
    for k in reversed(range(3)):
        src=levels[k]
        local=dict(zip(range(150,154),levels[k+1].slots))
        raw=specialize.copy('product_step',src.read,lambda v:local.get(v,v))
        pr=use(at(raw,d,src.m,src.b),pr)
        d=twice(d)
    m,b=levels[0].m,levels[0].b
    assert pr.f==amp.target(d,m,b)
    emit_lk.finish(path,gens([*parameters(),m,b],intros([p.f for p in space],pr)))



def eighth(t):
    for _ in range(3):
        t=mul(t,t)
    return t


class Local:
    def __init__(self,prime):
        import routing
        self.pr=prime
        pars=routing.parameters()
        @cache
        def rel(t,v):
            return routing.graph(*pars,t,v)
        self.cover=gens(pars,specialize.copy('narrow/lift',rel))

    def collision(self,a,x,e,b,m,B,pa0,pe,le,pos,enough,full):
        large=mul(self.pr.num(8),mul(a,a))
        core=at(self.cover,a,x,e,b,*parameters(),m,B)
        budget,local=opened(core,10)
        self.guards=[p.f for p in budget]
        self.room=LE(eighth(large),V(97))
        size=P.scale(self.pr.num(8),P.scale(a,weak_lt(le)))
        more=lt_le(at(D.gt,W.O),le_le(self.pr.derive(self.pr.two,self.pr.num(8),pa(5,self.pr.num(6))),
                    right(pa(12,mul(a,e),self.pr.num(8)),D.factor(self.pr.prod(pa0,pe),self.pr.num(8)))))
        value,temp=B,pos
        for _ in range(3):
            y,x=D.data(size)
            size=le_le(P.scale(x,size),left(pa(12,y,x),P.scale(y,size)))
            more=lt_le(more,D.factor(temp,value))
            temp=self.pr.prod(temp,temp)
            value=mul(value,value)
        ready=le_le(size,hyp(self.room))
        return apply(local,more,ready,pos,enough,full)

    def close(self,a,ha,result):
        return gens([a,*parameters()],intros([ha.f,*self.guards,self.room],result))


def argument(log=False,depth=None):
    path="certs/narrow/" + ("logs.lk" if log else "argument.lk")
    if depth is not None:
        path="certs/narrow/finite_logs.lk"
    setup(path)
    P.init()
    W.subst_lemma=cache(W.subst_lemma)
    import divisors
    divisors.setup_divisors()
    import powers
    powers.setup_powers()
    import lengths
    lengths.setup_lengths()
    import cuts
    cuts.setup_cuts()
    import slots
    slots.setup_slots()
    import rows
    rows.setup_rows()
    import routing
    routing.setup_routes()
    import primes
    out=primes.close_gap(Local(primes))
    if log:
        from leanless.space import sufficient
        out=sufficient(out)
        if depth is not None:
            from leanless.finite import cap
            out=cap(out,depth)
    emit_lk.finish(path,intros(primes.log_axioms(),out))


def finish(log=False,finite=False):
    from concrete import permutation,logarithm
    path="certs/narrow/" + ("square.lk" if log else "gap.lk")
    if finite:
        path="certs/narrow/finite.lk"
    W.run(path)
    W.subst_lemma=cache(W.subst_lemma)
    total=specialize.copy('log_total_full',EQ,permutation())
    rules=specialize.copy('log_rules_full',EQ,permutation())
    arg=specialize.copy("narrow/finite_logs" if finite else "narrow/logs" if log else "narrow/argument",logarithm())
    out=apply(arg,total,rules)
    if log:
        out=pack(total,rules,out)
    emit_lk.finish(path,out)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    {"finite_logs":lambda:argument(True,int(sys.argv[2])),"finite":lambda:finish(finite=True),'lift':lift_ratio,'argument':argument,'gap':finish,"logs":lambda:argument(True),"square":lambda:finish(True)}[sys.argv[1]]()
