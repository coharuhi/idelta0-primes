"""Integer contraction and capacity for the proposed product sample."""
from common import *
from leanless.rel import setup_log
from leanless.tiny import vs
from leanless.scale import doublings,squares,mul_le,raise_squares,increase,positive_double
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import sys


def start(path=None):
    global lg,f,O,Z,norm,adj,derive,num
    if path:
        setup(path)
        W.subst_lemma=cache(W.subst_lemma)
        P.init()
        import lengths as lg
        lg.setup_lengths()
    else:lg=setup_log('decay_logs')
    from leanless import space as f
    O,Z=W.O,W.Z
    norm,adj,derive=setup_normal()
    num=f.num


def log_double(x,px,lx,n):
    for _ in range(n):
        lx=proj(law(lg.step,x,D.data(lx)[1],lx),0)
        x,px=twice(x),twice_pos(px)
    return x,px,lx


def squeeze(k,low,ell,entry):
    # q=floor(k/16). Thus ell=log(k+1)<=q+4.
    def got(q,d,lq,ld,eq):
        size=f.two
        le,lt=D.under(num(16),k,at(D.zgt,num(15)),q,d,ld,eq)
        right0=right(norm(mul(num(16),suc(q)),doublings(suc(q),4)),D.discard(k,D.data(lt)[1],lt))
        def upper(j,lj,data):
            x,p,log=log_double(suc(q),at(D.zgt,q),data,4)
            first=lg.monotone(at(D.zgt,k),p,entry,log,right0)
            bound=D.from_succ(j,q,lj)
            for _ in range(4):bound=D.add_r(bound,O)
            res=le_le(first,bound)
            # 16ell <= 16q+64 <= k+64. 13*64 <=13k.
            l=mul(num(8),add(ell,num(48)))
            r=mul(num(7),k)
            two=twice(O)
            both=derive(mul(two,l),mul(two,r),increase(res,4),le,P.scale(num(13),low))
            return cancel_times(at(D.zgt,O),both)
        return lg.log_of(suc(q),at(D.zgt,q),upper)
    return f.divide(k,num(16),at(D.zgt,num(15)),got)


def lower_power(x,px,logx,n,fn):
    j=D.data(logx)[1]
    def iterate(y,py,ly,lb,h):
        if h==n:return fn(y,py,ly,lb)
        t=mul(y,x)
        pt=f.prod(py,px)
        def got(a,_,lt):
            bound=lg.product_bounds(py,px,ly,logx,lt)[0]
            return iterate(t,pt,lt,le_le(D.add_r(lb,j),bound),h+1)
        return lg.log_of(t,pt,got)
    return iterate(x,px,logx,pa(15,j),1)


def upper_power(x,px,lx,depth,fn):
    # The successor of the binary log at most doubles on squaring.
    def iterate(z,p,logz,upper,h):
        if h==depth:return fn(z,p,logz,upper)
        t=mul(z,z)
        pt=f.prod(p,p)
        def got(a,_,lt):
            bound=lg.product_bounds(p,p,logz,logz,lt)[1]
            j=D.data(logz)[1]
            lim=right(norm(suc(suc(twice(j))),twice(suc(j))),D.add_r(bound,O))
            return iterate(t,pt,lt,le_le(lim,plus_bounds(upper,upper)),h+1)
        return lg.log_of(t,pt,got)
    return iterate(x,px,lx,pa(15,suc(D.data(lx)[1])),0)


def tail(r,pr,k,lr,large):
    base,p0,l0=log_double(O,pa(6),lg.zero,64)
    low=left(norm(D.data(l0)[1],num(64)),lg.monotone(p0,pr,l0,lr,large))
    def got(ell,_,entry):
        estimate=squeeze(k,low,ell,entry)
        x,px,lx=log_double(suc(k),at(D.zgt,k),entry,47)
        def up(x0,px0,logx0,upper):
            left0=le_le(upper,left(norm(D.data(estimate)[1],D.data(upper)[0]),estimate))
            def down(r7,p7,log7,lower):
                both=le_le(left0,left(norm(D.data(lower)[1],D.data(estimate)[0]),lower))
                return f.log_smaller(px0,p7,logx0,log7,f.last_strict(both))
            return lower_power(r,pr,lr,7,down)
        return upper_power(x,px,lx,3,up)
    return lg.log_of(suc(k),at(D.zgt,k),got)


def strict_squares(smaller,positive,d):
    for _ in range(d):
        x,y=D.data(smaller)
        # x^2 <= xy < yy even if x=0.
        smaller=le_lt(P.scale(x,weak_lt(smaller)),D.mul_lt(smaller,positive))
        positive=f.prod(positive,positive)
    return smaller


def combine_powers(a,b,e,d):
    # e : a*b = c.  No normalisation expands a product of large degree.
    for _ in range(d):
        eq=combine(pa(11,a,a,mul(b,b)),
            lift(flip(pa(11,a,b,b)),lambda t:mul(a,t)),
            lift(pa(12,a,b),lambda t:mul(a,mul(t,b))),
            lift(pa(11,b,a,b),lambda t:mul(a,t)),
            flip(pa(11,a,b,mul(a,b))))
        e=trans(eq,P.both(e,e,mul))
        a,b=mul(a,a),mul(b,b)
    return e


def estimate(r,k,lr,pr,large,high,pn,ln,domain,precision,positive_width=False):
    xtail=tail(r,pr,k,lr,large)
    print('tail',W.total_lines,flush=True)
    # n <= H^(2^42) <= r^(2^46).
    cap=le_le(domain,raise_squares(high,42))
    def got(y,py,ly,upper):
        j=D.data(ln)[1]
        l=lg.monotone(pn,py,ln,ly,cap)
        # Leave a unit of slack for rounding widths up to at least one.
        bound=le_le(D.add_r(l,O),upper) if positive_width else le_le(l,le_le(weak_lt(at(D.gt,D.data(ly)[1])),upper))
        twoj=plus_bounds(bound,bound)
        small=le_lt(raise_squares(twoj,3),xtail)
        p7=pr
        for _ in range(6):p7=f.prod(p7,pr)
        val=strict_squares(small,p7,13)
        print('contraction',W.total_lines,flush=True)
        budget=le_le(precision,raise_squares(high,9))
        # c * (2j)^65536 <= r^8192 * (2j)^65536 < r^65536.
        upper0=pr
        for _ in range(13):upper0=f.prod(upper0,upper0)
        lower=mul_le(budget,pa(15,D.data(val)[0]))
        result=le_lt(lower,D.mul_l(upper0,val))
        r7=D.data(p7)[1]
        eq=combine_powers(r,r7,norm(mul(r,r7),squares(r,3)),13)
        return D.H(eq,result)
    return upper_power(r,pr,lr,46,got)


def main(path=None,positive_width=False):
    start(path)
    r,h,n,j,c=vs(1600,5)
    large=hyp(LE(doublings(O,64),r))
    low=hyp(LE(squares(r,3),h))
    high=hyp(LE(h,squares(r,4)))
    pn=f.yes(n)
    ln=hyp(R(n,j))
    domain=hyp(LE(n,squares(h,42)))
    precision=hyp(LE(c,squares(h,9)))
    p0=positive_double(O,pa(6),64)
    pr=lt_le(p0,large)
    def got(k,_,lr):
        return estimate(r,k,lr,pr,large,high,pn,ln,domain,precision,positive_width)
    profit=lg.log_of(r,pr,got)
    # m=2r^3 <= r^4, so (m^2)^32768 <= H^32768.
    two=pa(15,twice(O))
    for k in range(1,64):
        v=doublings(O,k)
        two=le_le(two,D.in_sum(v,v))
    m=mul(r,twice(mul(r,r)))
    a=f.power(r,3)
    small=mul_le(le_le(two,large),pa(15,a))
    short=right(norm(mul(r,a),squares(r,2)),left(norm(mul(twice(O),a),m),small))
    enough=raise_squares(le_le(mul_le(short,short),low),15)
    proof=f.close([r,h,n,j,c],[large,low,high,pn,ln,domain,precision],pair(profit,enough))
    W.finish(intros(lg.log_axioms(),proof))


def link():
    from concrete import permutation,logarithm
    import inst as specialize
    setup('certs/narrow/decay.lk')
    W.subst_lemma=cache(W.subst_lemma)
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    result=apply(specialize.copy('narrow/decay_logs',logarithm()),total,laws)
    W.finish(pack(total,laws,result))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if len(sys.argv)>1:link()
    else:main()
