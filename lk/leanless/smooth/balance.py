"""Extract numerical prefix sums controlled by a single, arithmetically read word.
No quantification over functions. The outputs are two ordinary tape numbers."""
from leanless.smooth.tools import *
from leanless.smooth.spelling import Spelling
from leanless import choices as C
from leanless.linear import isdigit


class Matrix:
    def __init__(self,frame,Q,m,s,T,w,V,atom=R):
        self.t,self.Q,self.m,self.s,self.T,self.w,self.V,self.atom=frame,Q,m,s,T,w,V,atom
        self.spell=Spelling(frame,m,Q)

    def value(self,r,i,x,y):
        return self.atom(r,add(mul(add(mul(i,self.V),x),self.V),y))

    def valid(self,r,i):
        a,b,c,d=vs(1303,4)
        V=self.V
        unique=every([(c,V),(d,V)],IF(self.value(r,i,c,d),AND(EQ(c,a),EQ(d,b))))
        return some([(a,V),(b,V)],conj(self.value(r,i,a,b),LE(b,add(self.w,a)),LE(a,add(self.w,b)),unique))

    def ready(self,r):
        i=V(1202)
        return Ball(i,self.m,self.valid(r,i))

    def payment(self,r,i,t,u,word):
        p,q,a,b,x,y=vs(230,6)
        f=self.t.read
        flag=self.spell.bit(word,i)
        data=conj(f(t,i,p),f(t,suc(i),q),f(u,i,a),f(u,suc(i),b),
                  self.value(r,i,x,y),EQ(q,add(p,add(x,y))),
                  IF(flag,EQ(b,add(a,x))),IF(-flag,EQ(b,add(a,y))))
        return some([(k,self.Q) for k in (p,q,a,b)]+[(x,self.V),(y,self.V)],data)

    def ledgers(self,r,word):
        t,u,x,y,i=vs(225,5)
        Z=W.Z
        f=self.t.read
        cost=twice(mul(self.m,self.w))
        data=conj(f(t,Z,Z),f(u,Z,Z),f(t,self.m,x),f(u,self.m,y),
                  Ball(i,self.m,self.payment(r,i,t,u,word)),
                  LE(mul(self.s,twice(y)),add(mul(self.s,x),cost)),
                  LE(mul(self.s,x),add(mul(self.s,twice(y)),cost)))
        return some([(t,self.t.size),(u,self.t.size),(x,self.Q),(y,self.Q)],data)

    def outcome(self,N):
        word,r=V(1000),V(1400)
        return Bex(word,N,Ball(r,self.T,IF(self.ready(r),self.ledgers(r,word))))


def main():
    start('balance')
    Z,O=W.Z,W.O
    T=Tape(vs(80,4))
    h,rad,U,m=T.pars
    Q,L,T0=V(97),V(85),V(86)
    a0,u,K,N=vs(1100,4)
    rows,width,Vmax=vs(1300,3)
    s=suc(a0)
    d=suc(u)
    M=mul(d,twice(mul(s,s)))
    J=add(M,mul(d,suc(s)))
    terms=[*T.pars,Q,L,T0,a0,u,K,N,rows,width,Vmax]
    operands,raw=open_n(at(reuse.copy(ROOT/'means' if (ROOT/'means.lk').exists() else 'narrow/means'),*terms),21)
    matrix=Matrix(T,Q,M,s,rows,width,Vmax)
    small=le_le(le_le(D.in_sum(M,mul(d,suc(s))),D.in_sum(J,suc(suc(twice(M))))),
             le_le(operands[11],operands[5]))
    bit_rule=cut(small,matrix.spell.prove())
    stats('word')
    word,r,A,B,sp,p,sc,c=V(1000),V(1400),V(1406),V(1407),*vs(251,4)
    i,x,y,b,a,e,g,v,w=vs(255,9)
    i0,x0,y0,j,k,l,o=vs(180,3)+vs(270,4)
    f=T.read
    lr=hyp(LT(r,rows))
    ready=hyp(matrix.ready(r))
    def got(lw,allrows):
        def row(la,lb,tot,chosen,up,down):
            def sums(lsp,lp,_,p0,step0,_end,p1):
                def selected(lsc,lc,_,c0,step1,final,c1):
                    edge0=inst(step1,i0,hyp(LT(i0,M)))
                    tgt=matrix.spell.valid(sc,word)
                    body=-W.expr[-tgt][2]
                    body=W.expr[-W.expr[-body][2]][2]
                    def branch(lx,lv,ly,lw0,xl,_,yh,_2,move):
                        def side(lj,lk,value,opts):
                            def take(bit):
                                arg=proj(hyp(D.data(opts)[int(bit)]),0)
                                return ors(arg,isdigit(y0,x0,not bit),not bit)
                            return cases(opts,take(False),take(True))
                        shape=peel(move,[j,k],2,side)
                        return intro_exists(body,[(x0,lx),(y0,ly)],pack(xl,yh,shape))
                    valid=pair(final,intro_all([(i0,M)],peel(edge0,[x0,v,y0,w],5,branch)))
                    check(tgt,valid)
                    li=hyp(LT(i,M))
                    def pair_step(lx,la,ly,lb,_,pa0,_1,pb,pay):
                        def values(lj,lk,val,info):
                            total=proj(info,1)
                            def take(lv,le,lw0,lg,xl,ca,yh,cb,move):
                                flag=matrix.spell.bit(word,i)
                                on,off=split(law(bit_rule,sc,word,i,v,w,lsc,
                                    lt_trans(lw,operands[16]),li,lv,lw0,valid,xl,yh))
                                def use_move(ll,lo,other,opts):
                                    def match(lx0,ly0,entry):
                                        uniq=split(entry,4)[3]
                                        j0,k0=split(law(uniq,j,lj,k,lk,val))
                                        l0,o0=split(law(uniq,l,ll,o,lo,other))
                                        return pair(trans(l0,flip(j0)),trans(o0,flip(k0)))
                                    ej,ek=split(wrap_ex(inst(ready,i,li),vs(280,2),match))
                                    def both(bit):
                                        which,increment=split(hyp(D.data(opts)[int(bit)]))
                                        truth=use(on if bit else off,which)
                                        actual=trans(increment,lift(ej if bit else ek,lambda q:add(e,q)))
                                        failure=absurd(truth,hyp(-truth.f),EQ(g,add(e,k if bit else j)))
                                        if bit:return pair(intro(flag,actual),intro(-flag,failure))
                                        return pair(intro(flag,failure),intro(-flag,actual))
                                    return cases(opts,both(False),both(True))
                                rules=peel(move,[l,o],2,use_move)
                                dst=matrix.payment(r,i,p,c,word)
                                return intro_exists(dst,[(a,la),(b,lb),(e,le),(g,lg),(j,lj),(k,lk)],
                                      pack(pa0,pb,ca,cb,val,total,rules))
                            return peel(inst(step1,i,li),[v,e,w,g],5,take)
                        return peel(pay,[j,k],2,values)
                    steps=intro_all([(i,M)],peel(inst(step0,i,li),[x,a,y,b],5,pair_step))
                    steps=gen(V(229),at(steps,V(229)))
                    return intro_exists(matrix.ledgers(r,word),[(p,lp),(c,lc),(A,la),(B,lb)],
                           pack(p0,c0,p1,c1,steps,up,down))
                return peel(chosen,[sc,c],5,selected)
            return peel(tot,[sp,p],5,sums)
        one=peel(law(allrows,r,lr,ready),[A,B],4,row)
        out=intro_all([(r,rows)],intro(ready.f,one))
        return give(matrix.outcome(N),word,lw,out)
    result=get(raw,word,got)
    finish(close(terms,operands,result))


if __name__=='__main__':main()
