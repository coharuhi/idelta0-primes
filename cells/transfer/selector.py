"""One description for all the requested slice candidates.

This step needs only pointwise links between the reference column and
the real, positively indexed candidates. The selection rule uses neither
the reference flag nor the root flags.
"""
from catalog import *


class Selector(Catalog):
    def value_address(self,o):return add(self.valbase,mul(o,suc(self.p)))
    def target(self,o,v):return R(self.value_address(o),v)
    def value(self,o,v,s,z):
        addr=add(suc(self.value_address(o)),s)
        return R(addr,self.join(v,z))

    def bit_at(self,o,v,t):return R(add(o,t),v)
    def root_at(self,o,v,s):return R(add(add(o,self.n),s),v)

    def good_at(self,o,v):
        b=V(6201)
        return Bex(b,self.C.B,AND(self.read_score(o,v).graph(self.n,b),LE(add(self.P,self.err),b)))

    def trial(self,o,s,z,v):
        return conj(LT(W.Z,v),self.value(o,v,s,z),self.good_at(o,v))

    def determined(self,o,s,z):
        u,v=vs(6411,2)
        only=Ball(v,self.C.codes,IF(self.trial(o,s,z,v),EQ(v,u)))
        return Bex(u,self.C.codes,conj(self.target(o,u),self.trial(o,s,z,u),only))

    def link(self,o):
        u,t,s,z,v=vs(6413,5)
        cmp=Ball(t,self.n,IF(self.bit_at(o,W.Z,t),self.bit_at(o,u,t)))
        others=Ball(v,self.C.codes,chain(LT(W.Z,v),self.value(o,v,s,z),-EQ(v,u),self.root_at(o,v,s)))
        values=Ball(s,self.p,Bex(z,self.p,AND(self.value(o,u,s,z),others)))
        return Bex(u,self.C.codes,conj(LT(W.Z,u),self.target(o,u),cmp,values))

    def value_links(self):
        i,g,k,y=vs(6418,4)
        one=self.link(self.short_offset(i,g,False))
        two=self.link(self.short_offset(i,g,True))
        brief=every([(i,self.T0),(g,self.C.codes)],IF(self.seen(suc(i),g),AND(one,two)))
        term=Ball(y,self.p,self.link(self.long_offset(k,y)))
        full=Ball(k,self.C.codes,IF(self.long(k),term))
        return given([brief,full])

    def named(self,o):
        s,z=vs(6422,2)
        return some([(s,self.p),(z,self.p)],self.determined(o,s,z))

    def identify(self):
        C=self.C
        o,u,a,b,s,z=vs(6424,6)
        v=V(6412)
        link=hyp(self.link(o))
        done=hyp(self.certified(o))
        ok,unique=split(done)
        def chosen(lu,data):
            pos,ref,cmp,values=split(data,4)
            def col(j):return self.read_score(o,j),Indicator(C,lambda t:self.bit_at(o,j,t))
            le=compare_rows(C,self.n,col(W.Z),col(u),cmp)
            def pass_score(la,left0):
                g,large=split(left0)
                def lift0(U):
                    ge=le_le(large,take(le,(a,la,g),U))
                    return give(self.good_at(o,u),b,U[1],pair(U[2],ge))
                return read([(self.read_score(o,u),self.n,b)],lift0)
            own=get(ok,a,pass_score)
            def point(ls,excl):
                def image(lz,entry):
                    actual,comp=split(entry)
                    lv=hyp(LT(v,C.codes))
                    test=hyp(self.trial(o,s,z,v))
                    positive,val,good=split(test,3)
                    other=hyp(-EQ(v,u))
                    root=apply(inst(comp,v,lv),positive,val,other)
                    id0=prove_by_contra(other.f,pair(good,root),inst(excl,v,lv))
                    only=intro_all([(v,C.codes)],intro(test.f,id0))
                    body=pack(ref,pack(pos,actual,own),only)
                    ident=give(self.determined(o,s,z),u,lu,body)
                    return put(self.named(o),[(s,ls),(z,lz)],ident)
                return get(inst(values,s,ls),z,image)
            return get(unique,s,point)
        lemma=close([o],[link,done],get(link,u,chosen))
        stats('unique candidate from two field elements')
        return lemma

    def request(self,k,i,x):
        y,s,z=vs(6431,3)
        table=self.long_offset(k,y)
        body=conj(EQ(x,self.triple(y,s,z)),LT(i,self.C.B),self.howmany(k).graph(y,i),
                  self.determined(table,s,z))
        return some([(y,self.p),(s,self.p),(z,self.p)],body)

    def item(self,k,c,i):
        x=V(6438)
        return Bex(x,self.C.B,AND(self.tape.read(c,suc(i),x),self.request(k,i,x)))

    def record(self,k):
        i,c=V(6435),V(6436)
        body=AND(self.tape.read(c,W.Z,W.Z),Ball(i,self.length,self.item(k,c,i)))
        return Bex(c,self.tape.size,body)

    def archive(self,k,high,links,lemma):
        ranks=self.ranks(k,high)
        y,s,z=vs(6439,3)
        def exists(i,li,x,fn):
            want=Bex(x,self.C.B,self.request(k,i,x))
            def at_rank(ly,data):
                small,rank,passed=split(data,3)
                o=self.long_offset(k,y)
                won=apply(at(lemma,o),inst(links,y,ly),passed)
                def put0(ls,lz,ident):
                    d=self.triple(y,s,z)
                    ready=put(self.request(k,i,d),[(y,ly),(s,ls),(z,lz)],pack(refl(d),small,rank,ident))
                    return give(want,d,self.triple_small(ly,ls,lz),ready)
                return wrap_ex(won,[s,z],put0)
            return get(get(inst(ranks,i,li),y,at_rank),x,fn)
        tape=self.tape.comprehension(self.length,self.rooms,lambda i,x:self.request(k,i,x),exists,6434)
        stats('one code for all ranks')
        return check(self.record(k),tape)

    def brief_record(self,o):
        c,s,z=vs(6442,3)
        pair0=AND(EQ(c,self.join(s,z)),self.determined(o,s,z))
        return some([(c,self.P),(s,self.p),(z,self.p)],pair0)

    def file_short(self,o,passed,link,lemma):
        s,z=vs(6445,2)
        def code(ls,lz,hit):
            x=self.join(s,z)
            lx=join_pos(self.C.high[2],ls,lz,self.p)
            return put(self.brief_record(o),[(x,lx),(s,ls),(z,lz)],pair(refl(x),hit))
        return wrap_ex(apply(at(lemma,o),link,passed),[s,z],code)

    def collected(self):
        i,g,k=vs(6447,3)
        def seen(side):return self.brief_record(self.short_offset(i,g,side))
        a=some([(i,self.T0),(g,self.C.codes)],AND(self.seen(suc(i),g),OR(seen(False),seen(True))))
        b=Bex(k,self.C.codes,AND(self.long(k),self.record(k)))
        return a,b

    def collect(self,result,brief,full):
        lemma=self.identify()
        one,two=self.outcomes()
        short,long=self.collected()
        i,g,k=vs(6450,3)
        def got(li,lg,case):
            mark,which=split(case)
            a,b=split(use(many(brief,(i,li),(g,lg)),mark))
            t,u=W.expr[which.f][1:]
            left0=self.file_short(self.short_offset(i,g,False),hyp(t),a,lemma)
            right0=self.file_short(self.short_offset(i,g,True),hyp(u),b,lemma)
            win=cases(which,ors(left0,right0.f),ors(right0,left0.f,False))
            return ors(put(short,[(i,li),(g,lg)],pair(mark,win)),long)
        def several(lk,case):
            mark,high=split(case)
            tape=self.archive(k,high,use(inst(full,k,lk),mark),lemma)
            return ors(give(long,k,lk,pair(mark,tape)),short,False)
        return cases(result,wrap_ex(hyp(one),[i,g],got),get(hyp(two),k,several))


class Selection(Selector,Local):
    def __init__(self,C):
        C.codes=V(6409)
        Local.__init__(self,C)
        self.init_catalog()

    def parameters(self):return [self.T0,self.err,self.mark,self.long_mark,self.start0,self.stride,self.r,self.valbase,self.C.codes]


def prove(C):
    t=Selection(C)
    winning=hyp(OR(*t.outcomes()))
    links=t.value_links()
    proof=t.collect(winning,*links)
    statement=pack(t.raw_family,t.certified_laws,close([],[*links,winning],proof))
    return close(t.parameters(),[t.two,t.space],statement)


if __name__=='__main__':export(prove,*sys.argv[1:])
