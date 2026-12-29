"""Section 2, including q=K^2 and p=H^4. Emit primitive LK.
The three finite tables are hypotheses. No division in the pair law.
"""
from common import *
import local as L
from local import sq, prod
import polynomial as P
import sys


def prove(path):
    L.setup_local(path)
    Z,h,K,B,M,Vpay,Wgt,E = L.Z,L.q,L.K,L.B,L.M,L.Vpay,L.Wgt,L.E
    q=L.q=sq(K)
    p=sq(sq(h))
    n=L.P0=sq(p)
    u=prod(q,h,p)
    derive,adj=L.derive,L.adj
    kpos,kh=LT(Z,K),LE(K,h)
    pos=square_pos(hyp(kpos),K)
    hs=[kpos,kh]

    def at_end(kind,built,idx,xs):
        clauses,body=built
        marker=L.record(idx,kind,xs)
        bounds=[LT(x,B) for x in xs]
        hs.extend([*clauses,*bounds,marker])
        return use(L.many(at(body,idx),*[(x,hyp(b)) for x,b in zip(xs,bounds)]),hyp(marker))

    # Off-diagonal pairs. x is the number of agreeing field pairs.
    def law(now,old,bump):
        x,=bump
        return [LE(mul(q,x),add(n,u)),EQ(add(old[0],x),now[0])]

    def pair_bound(i,z):
        return LE(mul(q,z),mul(i,add(n,u)))

    def start():
        return L.ident_le(mul(q,Z),mul(Z,add(n,u)))

    def advance(prev,old,bump,now,facts):
        v,=old
        x,=bump
        both=adj(plus_bounds(prev,facts[0]),mul(q,add(v,x)),mul(suc(L.j),add(n,u)))
        return rw(facts[1],lambda t:pair_bound(suc(L.j),t),both)

    total=mul(n,M)
    size,tan=split(at_end(0,L.left_cell(),q,[M,Vpay]))
    earn=at_end(1,L.right_cell(),mul(n,q),[total,add(total,E),Wgt])
    loss=at_end(2,L.fold(2,1,1,law,pair_bound,start,advance),sq(M),[E])

    # H K^3 <= H^4 by three uses of K <= H. Hence u K <= n.
    lim=hyp(kh)
    room=derive(mul(u,K),n,P.scale(prod(h,p,K,K),lim),
                P.scale(prod(h,p,h,K),lim),P.scale(prod(h,p,h,h),lim))
    # M <= qK, qE <= (n+u)M^2. Charge n q^2 K for the error,
    # leaving another n q^2 K for the diagonal.
    partial=derive(mul(q,E),add(prod(n,sq(M)),prod(n,q,q,K)),
                   loss,P.scale(mul(u,M),size),P.scale(mul(q,M),room),
                   P.scale(mul(n,q),size))
    base=cancel_times(pos,derive(mul(q,add(mul(q,Vpay),sq(M))),
                          mul(q,twice(prod(q,K,M))),tan))
    lhs=mul(n,Vpay)
    rhs=add(Wgt,twice(prod(n,q,K)))
    paid=cancel_times(pos,derive(mul(q,lhs),mul(q,rhs),
                     P.scale(n,base),P.scale(q,earn),partial,P.scale(mul(q,n),size)))
    statement=gens([h,K,B,M,Vpay,Wgt,E],intros(list(dict.fromkeys(hs)),paid))
    assert not W.masks[abs(statement.f)]
    finish(statement)


def square_pos(kpos,K):
    return D.L(pa(9,K),D.mul_l(kpos,kpos))


if __name__=='__main__':prove(sys.argv[1])
