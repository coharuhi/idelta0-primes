"""Specialize the missed prefix edit theorem at the actual long reader.
No new symbol remains in the output, including in the induction matrices.
The decoder is partial. An outer guard proves functionality even before
establishing any of the intended arithmetic relations between parameters.
"""
import spread as S
import positive
import signs
import game
import sweep
import words
from leanless.smooth.tools import *
from leanless.orbit import packed
from pathlib import Path


def build_formula(configure=None):
    if configure is None:
        S.install_spread()
        cell=S.cell
    else:
        cell=configure()
    # In the main induction a selector handles the final cell call.
    # Here the decoder runs alone. Put the actual cell predicate inside.
    signs.cell=cell
    S.init(None)
    B,x,y=[S.V(i) for i in [35,37,38]]
    # Look up the code c and the zero-based slot i in the address 2^i B+c.
    def address(c,i,k):
        return S.both(S.eq(x,S.add(S.mul(k,B),c)),S.binpower(i,k))
    def legal(c,i,k):
        # At most one value per coefficient throughout the row.
        def one(t,j):
            return S.ex(S.p,lambda a:S.all0(S.p,lambda w:
                   S.imp(positive.decoded(c,t,j,w),S.eq(w,a))))
        return S.both(address(c,i,k),S.all0([S.plus(S.r),S.coeffs],one))
    def row(c,i,k):
        # Every coefficient is present. For slot i require exactly the
        # corresponding digits of y. The echo in another quantifier
        # checks that there is no second y matching this slot.
        def col(t,j):
            return S.ex(S.p,lambda a:S.both(positive.decoded(c,t,j,a),
                                  S.imp(S.eq(i,t),S.packed(y,j,a))))
        return S.both(address(c,i,k),S.all0([S.plus(S.r),S.coeffs],col))
    def call(test):return S.ex([B,S.plus(S.r),S.Big],test)
    return B,x,y,call(legal),call(row)


def main(kit,path,configure=None):
    setup(str(path))
    W.out.name=str(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    Bs,addr,ans,one,request=build_formula(configure)
    names={}
    for i in S.reachable([one,request]):
        op,*args=S.nodes[i]
        if op=='v':args=[5000+args[0]]
        else:args=[names[k] for k in args]
        y=W.syntax(op,*args)
        names[i]=y
        names[-i]=-y
    assert all(S.bounded[abs(f)] and S.uses[abs(f)]==1 for f in [one,request])
    print('components',[(S.length[abs(f)],words.rank[abs(f)]) for f in (one,request)],flush=True)
    B,x,y,f,g=[names[k] for k in (Bs,addr,ans,one,request)]
    z=V(4800)
    # Address and output guards also localize equality substitutions.
    def allowed(u):
        return Bex(x,suc(u),AND(EQ(x,u),f))
    def read(u,v):
        return Bex(x,suc(u),Bex(y,suc(v),conj(EQ(x,u),EQ(y,v),g)))
    def graph(u,v):
        return conj(allowed(u),read(u,v),Ball(z,B,IF(read(u,z),EQ(v,z))))
    raw=specialize.copy('padded',graph,directory=kit)
    stats('reader substituted in every step')
    L,b=V(401),V(508)
    numeric,th=open_n(at(raw,B,L,b),6)
    c,k,a,e=vs(402,4)
    who=add(mul(k,B),c)
    af=graph(who,a)
    ef=graph(who,e)
    fun=use(inst(split(hyp(af),3)[2],e,hyp(LT(e,B))),split(hyp(ef),3)[1])
    val=intro_all([(a,B),(e,B)],intros([af,ef],fun))
    # The proof only needs functionality on the dyadic slots.
    expected=-W.expr[th.f][1]
    guard=use(inst(inst(hyp(expected),c,hyp(LT(c,B))),k,hyp(LT(k,suc(L)))),hyp_dy(expected))
    assert guard.f==val.f
    proof=intro_all([(c,B),(k,suc(L))],intro(hyp_dy(expected).f,val))
    out=close([B,L,b],numeric,use(th,proof))
    extra=[V(j) for j in range(5001,5032) if W.masks[abs(out.f)] & (1<<j)]
    print('free parameters including n',len(extra),flush=True)
    out=gens(extra,out)
    assert not W.masks[abs(out.f)] and not out.ctx
    W.finish(out)


def hyp_dy(expected):
    # Extract the dyadic guard of the universally quantified address.
    def inner(g):return W.expr[-W.expr[-g][2]][2]
    return hyp(-W.expr[inner(inner(expected))][1])


if __name__=='__main__':
    packed.install()
    main(Path(sys.argv[1]),sys.argv[2])
