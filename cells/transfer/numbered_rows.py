"""Construct each local incidence table from the fixed parent and its children."""
from register import Register,Branches,Enumeration,build
from stable_cell import Stable
from located import Locations
from short import *


class Numbered:
    register_type=Register

    def __init__(self,C):
        # The two inner prefixes occur in the incidence predicate itself.
        self.C,self.K,self.A=C,V(4000),V(4860)
        f=self.cells=self.make_cells()
        self.prepare_selector(C,f)
        f.color_level=-5
        f.prepare()
        kh=hyp(LE(self.K,C.H))
        self.count_bound,self.index_laws=build(f,kh,level=-4)
        self.args0=x,b,t=vs(8116,3)
        rows=Branches(f,x,b,t)
        board=Enumeration(rows,C.family(self.index_laws)(x,b,t))
        self.register=self.register_type(board,V(4002),V(4800))
        C.edge=self.register.edge
        super().__init__(C)
        assert self.K==f.K and self.C.offset==self.register.addr and self.M==self.register.M

    def prepare_selector(self,C,f):pass

    def prepare_cells(self):return self.cells

    def shown(self):
        colors,rows,*rest=super().shown()
        return [self.index_laws,colors,gens(self.args0,rows),*rest]

    def word_witnesses(self):
        x,b,t=self.args0
        Q=self.cells.Q
        return [(x,self.C.X),(b,Q),(t,suc(Q)),*super().word_witnesses()]

    def view(self,post,y,b,t,s):
        row=s if post else add(self.S,s)
        return self.register.view(post,y,b,t,row,self.row(row))

    def pre_kept(self,j):
        x,b,t=self.args0
        u,c,d,y=vs(7907,4)
        z=add(self.old_index(u,c),d)
        rc=Stable(self.cells,x,y,b,t).agrees()
        return every([(u,self.P),(c,self.q),(d,self.q),(y,self.sample.X)],
                     IF(self.windows.ordered(j,z,x,y),rc))

    def post_kept(self,j):
        f=self.cells
        x,b,t=self.args0
        s,d,y,h=vs(7913,4)
        z=add(mul(s,self.q),d)
        alive=chain(f.select.kept(x,h,t),self.register.reading(h,s),
                    f.select.kept(y,h,mul(self.q,t)))
        return every([(s,self.S),(d,self.q),(y,self.sample.X)],
                     IF(self.other.ordered(j,z,x,y),Ball(h,f.N,alive)))

    def conditions_at(self,j):
        r=self.register
        board=r.board
        final=board.col.given(board.limit,self.M)
        regular=schema([final],self.requirements()[3].f)
        return [self.pre_kept(j),self.post_kept(j),regular]

    def sample_data(self,word,data):return conj(word,self.register.readable(),data)

    def read_data(self,body):return split(body,3)

    def merges(self):
        j,u=vs(7506,2)
        x,b,t=self.args0
        s=self.sample
        Q=self.cells.Q
        sample=self.stages.grid(self.T0,W.Z,'plain')
        parent=self.block(suc(j),x,b)
        conditions=chain(self.scale(j,t),LT(mul(b,mul(self.q,t)),Q),parent,
                         conj(*self.conditions_at(j)))
        data=every([(t,suc(Q)),(b,Q)],conditions)
        body=self.sample_data(sample.generated(u,x,False),data)
        row=some([(x,s.X),(self.C.offset,self.C.X)],body)
        return hyp(every([(j,self.J),(u,self.P)],row))

    def at_child(self,j,x,fn,inj,loc,u,lu,c,lc,d,ld,y,ly,word,done):
        link,lt,power,children,agree,matches=loc
        _,b,t=self.args0
        child=add(mul(b,self.q),c)
        lb,valid,rule=split(inst(children,c,lc),3)
        block=law(rule,u,d,y,ld,word)
        rows=law(self.child_rule,x,child,t,c,parts(power,[0,0]),fn,inj,inst(matches,c,lc))
        stable=use(many(agree,(u,lu),(c,lc),(d,ld),(y,ly)),word)
        return done(t,lt,child,lb,power,valid,block,rows,stable)

    def child_cap_from_matches(self,fn,inj,power,matches):
        c,v=vs(4412,2)
        x,b,t=self.args0
        lc=hyp(LT(c,self.q))
        rows=law(self.child_rule,x,add(mul(b,self.q),c),t,c,parts(power,[0,0]),
                 fn,inj,inst(matches,c,lc))
        A=self.child(c).given(self.M,v)
        bound=claim([A],proj(take(rows,A),0))
        return check(self.partition()[1].f,intro_all([(c,self.q)],bound))

    def cover_parent(self,j,post,high,branch_laws):
        f,R=self.cells,self.register
        x,b,t=self.args0
        s,d,y,v,h=vs(7913,5)
        k=V(7856)
        T=mul(self.q,t)
        z=add(mul(s,self.q),d)
        args=[(s,self.S),(d,self.q),(y,self.sample.X)]
        ls,ld,ly=given([LT(a,n) for a,n in args])
        word=hyp(self.other.ordered(j,z,x,y))
        rule=use(many(post,(s,ls),(d,ld),(y,ly)),word)
        view=self.view(True,y,b,T,s)
        lk,edge=given([LT(k,self.M),R.edge(s,k)])
        def actual(X,read0):
            _,_,c,lc,i,li,g,lg,entry=X
            choices=proj(many(branch_laws,(c,lc),(i,li)),1)
            picked=split(entry,3)[2]
            _,alive,_,inside,_,_=split(use(inst(choices,g,lg),picked),6)
            new=apply(inst(rule,g,lg),alive,read0)
            target=Bex(V(7857),f.N,AND(R.image(k,V(7857)),view.cell.member(V(7857))))
            return give(target,g,lg,pair(R.represented(X),pair(new,inside)))
        found=R.from_row(k,lk,s,ls,edge,actual)
        covers=check(view.cover(),intro_all([(k,self.M)],intro(edge.f,found)))
        lh=hyp(LT(h,f.Q))
        data=self.place_data(suc(j),y,v,h)
        same=law(high,z,y,h,lh,v,word,*given(data))
        equal,block=split(same)
        at_width=rw(flip(equal),lambda r:self.view(True,y,b,r,s).cover(),covers)
        there=rw(flip(block),lambda a:self.view(True,y,a,v,s).cover(),at_width)
        good=intro_all([(v,suc(f.Q)),(h,f.Q)],intros(data,there))
        return check(self.post_location(j,x),intro_all(args,intro(word.f,good)))

    def further_laws(self,fn,branch_laws):pass

    def local_conditions(self,j,lj,lt,lb,power,actual,parent,local):
        _,b,t=self.args0
        return apply(many(local,(t,lt),(b,lb)),power,actual,parent)

    def sample_at(self,j,lj,u,lu,ready):
        x=self.args0[0]
        return wrap_ex(many(self.merges(),(j,lj),(u,lu)),[x,self.C.offset],ready)

    def get_board(self,j,lj,u,lu,emit):
        R=self.register
        x,b,t=self.args0
        T=V(8119)
        self.prepare_matches()
        loc=Locations(self.windows,self.other,self.bits,self.J,self.cells.Q,self.top_cell,
                      self.last_digit,self.q_power,self.headroom)
        positions=loc.lemma()
        self.stable=Stable(self.cells,*vs(8112,4)).transfer()
        stats('locate all children of a single parent and transport the cell test')
        final=R.board.col.given(R.board.limit,self.M)
        R.bind(R.board.theorem(self.count_bound),final)
        fn,inj=R.functions()
        owns=R.ownership()
        c=V(8092)
        view=self.view(False,x,add(mul(b,self.q),c),t,c)
        matches=intro_all([(c,self.q)],R.matching(c,hyp(LT(c,self.q)),view))
        branch_laws=R.rows.laws()
        self.further_laws(fn,branch_laws)
        stats('numbered entries give the required map, ownership and correspondence')
        def ready(lx,lo,body):
            word,readable,local=self.read_data(body)
            freq=R.frequency(readable)
            def window(lt,lT,lb,info):
                power,_,grow,room,parent,children,high=split(info,7)
                actual=rw(grow,lambda z:LT(mul(b,z),self.cells.Q),room)
                facts=self.local_conditions(j,lj,lt,lb,power,actual,parent,local)
                high=rw(grow,lambda r:self.height_rule(j,x,r,b),high)
                def numbered(lm,total):
                    A=(self.M,lm,total)
                    def obtain(fn0,inj0,own0,freq0,select0,rules):
                        cap=self.child_cap_from_matches(fn0,inj0,power,select0)
                        pre,post,regular=self.extract_conditions(j,facts,A,power)
                        context=(word,lt,power,children,pre,select0)
                        first=self.before_merge(j,x,fn0,inj0,context)
                        covers=self.cover_parent(j,post,high,rules)
                        last=self.after_merge(j,x,inj0,covers)
                        all0=[own0,freq0,cap,regular,*self.verified,first,last]
                        good=[cut(parts(power,[0,0]),cut(R.small,p)) for p in all0]
                        params=[(x,lx),(b,lb),(t,lt),(D.data(lo)[0],lo),(self.M,under(R.small))]
                        return cut(parts(power,[0,0]),emit(x,lx,word,params,good))
                    out=obtain(fn,inj,owns,freq,matches,branch_laws)
                    return cut(lm,cut(total,out))
                return get(at(R.board.col.total,R.board.limit),self.M,numbered)
            return wrap_ex(at(inst(positions,j,lj),x),[t,T,b],window)
        return self.sample_at(j,lj,u,lu,ready)

    def height_rule(self,j,x,T,b):
        y,z,r,h=vs(8007,4)
        rule=chain(self.other.ordered(j,z,x,y),*self.place_data(suc(j),y,r,h),
                   AND(EQ(r,T),EQ(h,b)))
        return A(z,A(y,Ball(h,self.cells.Q,A(r,rule))))

    def extract_conditions(self,j,facts,final,power):
        pre,post,regular=split(facts,3)
        return pre,post,take(regular,final)
