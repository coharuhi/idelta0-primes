"""Close the range up to 2^(2^d) for each fixed d. The resulting formula is arithmetic."""
from base import *
from leanless.conditional import eighth
import lengths as lg


def sq(t):
    return mul(t,t)


def repeated(t,n):
    for _ in range(n):
        t=sq(t)
    return t


def squared(p):
    y,x=D.data(p)
    return le_le(P.scale(x,p),left(pa(12,y,x),P.scale(y,p)))


def weight(j):
    return suc(suc(suc(j)))


def available(y,x):
    i,k=vv(3910,2)
    return conj(positive(y),positive(x),nest([(i,y),(k,x)],
                      conj(R(y,i),R(x,k),LE(sq(weight(i)),k))))


def certify(y,x,py,px,ly,lx,room):
    i,k=D.data(ly)[1],D.data(lx)[1]
    out=emit_witness(-W.expr[W.expr[-available(y,x)][2]][2],i,lg.log_bound(y,py,ly),
                     k,lg.log_bound(x,px,lx),pack(ly,lx,room))
    return pack(py,px,out)


def initial():
    x,px,lx=O,pa(6),lg.zero
    for _ in range(16):
        lx=proj(law(lg.step,x,D.data(lx)[1],lx),0)
        x,px=twice(x),twice_pos(px)
    ly=proj(law(lg.step,O,Z,lg.zero),0)
    room=same_le(norm(sq(weight(suc(Z))),D.data(lx)[1]))
    return x,certify(two,x,twice_pos(pa(6)),px,ly,lx,room)


def raise_step():
    y,x=variables(2)
    prior=hyp(available(y,x))
    py,px,logs=split(prior,3)
    y2,x2=sq(y),sq(x)
    py2,px2=prod(py,py),prod(px,px)
    x4,px4=sq(x2),prod(px2,px2)
    def advance(i,k,li,lk,info):
        ly,lx,room=split(info,3)
        def got(j,lj,ly2):
            bound=lg.product_bounds(py,py,ly,ly,ly2)[1]
            new=derive(weight(j),twice(weight(i)),bound,pa(5,two))
            def once(u,lu,lx2):
                first=lg.product_bounds(px,px,lx,lx,lx2)[0]
                def twice0(v,lv,lx4):
                    last0=lg.product_bounds(px2,px2,lx2,lx2,lx4)[0]
                    target=derive(sq(weight(j)),v,squared(new),*[room]*4,first,first,last0)
                    return certify(y2,x4,py2,px4,ly2,lx4,target)
                return lg.log_of(x4,px4,twice0)
            return lg.log_of(x2,px2,once)
        return lg.log_of(y2,py2,got)
    return close([y,x],[prior],many_get(logs,2,advance))


def limit(a,n,small,big):
    # 8 <= n^4 and a^2 <= n^4.
    pn=lt_le(twice_pos(pa(6)),big)
    low=le_le(derive(num(8),sq(sq(two)),pa(5,num(8))),squared(squared(big)))
    high=squared(le_le(small,D.factor(pn,n)))
    y,x=D.data(low)
    head=le_le(right(pa(12,sq(a),y),left(pa(12,sq(a),x),P.scale(sq(a),low))),P.scale(y,high))
    for _ in range(3):
        head=squared(head)
    assert head.f==LE(eighth(mul(num(8),sq(a))),repeated(n,6))
    return head


def cap(sufficient,d):
    step=raise_step()
    x,proof=initial()
    y=two
    for _ in range(d+6):
        proof=law(step,y,x,proof)
        y,x=sq(y),sq(sq(x))
    py,px,logs=split(proof,3)
    n=two
    big=same(two)
    for _ in range(d):
        big=le_le(big,D.factor(lt_le(twice_pos(pa(6)),big),n))
        n=sq(n)
    a=V(3015)
    ha,small=hyp(LE(num(6),a)),hyp(LE(a,n))
    bound=limit(a,n,small,big)
    pa0=lt_le(at(D.zgt,num(5)),ha)
    pt=prod(at(D.zgt,num(7)),prod(pa0,pa0))
    for _ in range(3):
        pt=prod(pt,pt)
    def got(i,k,li,lk,data):
        ly,lx,room=split(data,3)
        def logt(e,le,lt):
            least=lg.monotone(pt,py,lt,ly,bound)
            fit=le_le(squared(inc(inc(inc(least)))),room)
            return law(sufficient,a,x,e,k,ha,px,lt,lx,fit)
        return lg.log_of(D.data(pt)[1],pt,logt)
    return close([a],[ha,small],many_get(logs,2,got))
