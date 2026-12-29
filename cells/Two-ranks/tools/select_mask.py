"""Transfer a comparison from all rows to one column.
Two arbitrary binary arrays are the even and odd sections of free R.
Proof inputs are the two completely instantiated transpose proofs.
"""
import transpose as T
from transpose import *


class Grid:
    def __init__(self,laws,frames):
        _,A,_,_,B,_=frames
        u,v,self.turn=split(laws,3)
        self.cols=Frame(u,A)
        self.rows=Frame(v,B)
        self.data=pair(u,v)


def main(kit,path,quick=False):
    global Z,O,M,N,a,b,d,i,t,u,v,s,r,e,f,g,h,A,C,cost,norm,adj
    setup(str(path))
    W.out.name=str(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    Z,O=T.Z,T.O=W.Z,W.O
    norm,adj,_=setup_normal()
    X,k=vs(1900,2)
    M,N,a,b,d,i,t,u,v,s,r,e,f,g,h,A,C=vs(7130,17)
    frames=vs(7100,6)
    others=vs(7110,6)
    def raw(atom):
        if not quick:return specialize.copy('padded',atom,directory=kit)
        ids=[0]
        def look(z):return ids[z] if z>0 else -ids[-z]
        for line in (kit/'padded.goal').read_text().splitlines():
            op,*args=line.split()
            w=list(map(int,args))
            if op=='goal':return hyp(look(w[0]))
            u0=w if op=='v' else list(map(look,w))
            ids.append(atom(*u0) if op=='R' else W.syntax(op,*u0))
    cond,left0=open_n(at(raw(lambda x,y:R(twice(x),y)),X,k),3)
    right0=apply(at(raw(lambda x,y:R(suc(twice(x)),y)),X,k),*cond)
    stats('two complete double-counting theorems')
    def start(*args):
        *ls,first=args
        left=Grid(first,frames)
        def pair0(*args):
            *rs,second=args
            right=Grid(second,others)
            result=prove(left,right)
            proof=pack(left.data,right.data,result)
            def limits(xs):return [(xs[0],k),(xs[1],X),(xs[2],suc(xs[1])),
                                   (xs[3],k),(xs[4],X),(xs[5],suc(xs[4]))]
            lim=limits(frames)+limits(others)
            return put(some(lim,proof.f),list(zip(frames+others,ls+rs)),proof)
        return wrap_ex(right0,others,pair0)
    out=close([X,k],cond,wrap_ex(left0,frames,start))
    if quick:print('proof skeleton complete',len(out.ctx))
    else:W.finish(out)


def prove(L,R0):
    limit=V(1901)
    for _ in range(2):limit=mul(limit,limit)
    limit=mul(limit,mul(limit,limit))
    lm,ln=hyp(LE(M,limit)),hyp(LE(N,limit))
    some_col=hyp(LT(Z,N))
    def row(f):return f.rows.col(N,ln,i)
    def col(f):return f.cols.col(M,lm,i)
    def line(w,x,y):return LE(mul(a,x),add(mul(b,y),mul(d,w)))
    def readings(cols,scale):
        vals=T.args(scale,[u,v],cols)
        return [(x,l,h0) for x,l,h0 in vals]
    given=hyp(Ball(i,M,T.schema(readings([row(L),row(R0)],N),line(N,u,v))))
    cu,cv=readings([col(L),col(R0)],M)
    win=some([(i,N),(u,L.cols.B),(v,R0.cols.B)],conj(cu[2].f,cv[2].f,line(M,u,v)))
    failed=hyp(-win)
    # Sum the given row inequalities. If no column works, sum the
    # reversed column inequalities, with one extra unit per column.
    def accumulate(rev):
        width,height=(M,N) if rev else (N,M)
        lw,lh=(lm,ln) if rev else (ln,lm)
        tables=[(k.cols if rev else k.rows) for k in (L,R0)]
        p,q=totals=[k.rect(width,lw,height,lh) for k in tables]
        def parts(idx,x,y):
            l=mul(a,x)
            r=add(mul(b,y),mul(mul(d,width),idx))
            return (add(r,idx),l) if rev else (l,r)
        def vals(i0):return T.args(i0,[u,v],totals)
        def base0(P1,Q1):
            init=same_le(norm(*parts(Z,Z,Z)))
            init=rw(flip(p.zero(P1)),lambda z:LE(*parts(Z,z,Z)),init)
            return rw(flip(q.zero(Q1)),lambda z:LE(*parts(Z,u,z)),init)
        start0=intro(LE(Z,height),claim(vals(Z),base0(*vals(Z))))
        formula=IF(LE(i,height),T.schema(vals(i),LE(*parts(i,u,v))))
        gate=hyp(LE(suc(i),height))
        earlier=lt_le(next_gt(i),gate)
        U,V=vals(suc(i))
        def step(S,R1,E,F):
            prev=take(use(hyp(formula),weak_lt(earlier)),S,R1)
            if rev:
                desired=line(M,e,f)
                yes=put(win,[(i,earlier),(e,E[1]),(f,F[1])],pack(E[2],F[2],hyp(desired)))
                strict=prove_by_contra(desired,yes,failed)
                gain=D.discard(add(mul(b,f),mul(d,M)),mul(a,e),strict)
            else:gain=take(inst(given,i,earlier),E,F)
            up=p.step(i,earlier,U,S,E)
            down=q.step(i,earlier,V,R1,F)
            total=adj(plus_bounds(prev,gain),*parts(suc(i),add(s,e),add(r,f)))
            total=rw(flip(up),lambda z:LE(*parts(suc(i),z,add(r,f))),total)
            return rw(flip(down),lambda z:LE(*parts(suc(i),u,z)),total)
        more=read([(p,i,s),(q,i,r),(tables[0].col(width,lw,i),width,e),
                   (tables[1].col(width,lw,i),width,f)],step)
        full=induction(i,formula,start0,intro(gate.f,claim([U,V],more)))
        return p,q,use(at(full,height),pa(15,height))
    rows_l,rows_r,sum_rows=accumulate(False)
    stats('sum of row comparisons')
    cols_l,cols_r,sum_cols=accumulate(True)
    stats('sum of column failures')
    def transposed(k):return use(at(use(at(k.turn,M),lm),N),ln)
    def end(S,R1,E,F):
        p=take(sum_rows,S,R1)
        q=take(sum_cols,E,F)
        first=take(transposed(L),E,S)
        second=take(transposed(R0),F,R1)
        total=lambda x:add(mul(b,x),mul(mul(d,N),M))
        p=rw(flip(first),lambda z:LE(mul(a,z),total(r)),p)
        p=rw(flip(second),lambda z:LE(mul(a,e),total(z)),p)
        bad=adj(q,add(total(f),N),mul(a,e))
        more=D.L(pa(1,total(f)),D.add_l(total(f),some_col))
        return prove_by_contra(failed.f,lt_le(more,bad),p)
    final=read([(rows_l,M,s),(rows_r,M,r),(cols_l,N,e),(cols_r,N,f)],end)
    stats('selected one column')
    return gens([M,N,a,b,d],intros([lm.f,ln.f,some_col.f,given.f],final))


if __name__=='__main__':
    packed.install()
    main(Path(sys.argv[1]),sys.argv[2],len(sys.argv)>3)
