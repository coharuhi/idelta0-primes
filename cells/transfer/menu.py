"""Separate operational rows from the indices available to a reader.
The two tests of a paired comparison may use different short descriptions.
Each long comparison may select its own entry in the public menu.
"""
from geometry import Geometry
from slices import *


class Menu(Geometry):
    def __init__(self,C):
        Geometry.__init__(self,C)
        self.rows0=copy(self)
        self.rows0.mark,self.rows0.long_mark=vs(6810,2)

    def all_args(self):
        return [*super().all_args(),self.rows0.mark,self.rows0.long_mark]

    def long_entry(self,k,h,y):
        part=self.ledger(k,add(k,self.P),mul(y,self.P),self.long_offset(h,y))
        return Ball(y,self.p,part)

    def decode_entry(self,gain,k,h,data,bad):
        return self.long_result(gain,h,data,bad,source=k)

    def assignments(self):
        t=self.rows0
        U=self.C.codes
        i,g,k,y,h=vs(6812,5)
        v=twice(W.O)
        def entry(second):
            l,r=(add(suc(g),v),suc(g)) if second else (g,add(g,v))
            table=self.ledger(l,r,W.Z,self.short_offset(i,h,second))
            return Bex(h,U,AND(self.seen(suc(i),h),table))
        response=AND(entry(False),entry(True))
        short=every([(i,self.T0),(g,U)],IF(t.seen(suc(i),g),response))
        covered=Bex(h,U,AND(self.long(h),self.long_entry(k,h,y)))
        long=Ball(k,U,IF(t.long(k),covered))
        return given([short,long])

    def premises(self):
        t=self.rows0
        return [*t.assumptions(),*t.structure(),*t.bridges(),*self.assignments()]

    def recognize(self):
        t=self.rows0
        *stages,small,large=self.premises()
        failure=apply(t.consequence(),*stages)
        gain=self.gain_lemma()
        brief,full=self.outcomes()
        i,g,k,h=vs(6817,4)
        v=twice(W.O)
        def one(li,lg,data):
            mark,which=split(data)
            pre,post=split(use(many(small,(i,li),(g,lg)),mark))
            def side(second,excess):
                def assignment(lh,data):
                    active,controls=split(data)
                    l,r=(add(suc(g),v),suc(g)) if second else (g,add(g,v))
                    def table(b):return self.short_offset(i,h,b)
                    cert=self.short_result(gain,l,r,table(second),controls,excess)
                    choice=ors(cert,self.certified(table(not second)),not second)
                    return ors(put(brief,[(i,li),(h,lh)],pair(active,choice)),full)
                return get(post if second else pre,h,assignment)
            x,y=W.expr[which.f][1:]
            return cases(which,side(False,hyp(x)),side(True,hyp(y)))
        def several(lk,data):
            mark,bad=split(data)
            def assignment(lh,entry):
                active,ledgers=split(entry)
                many0=self.decode_entry(gain,k,h,ledgers,bad)
                return ors(give(full,h,lh,pair(active,many0)),brief,False)
            return get(use(inst(large,k,lk),mark),h,assignment)
        result=cases(failure,wrap_ex(hyp(t.short_failure()),[i,g],one),
                     get(hyp(t.long_failure()),k,several))
        stats('choose public controls independently of comparison addresses')
        return result


def prove(C):
    t=Menu(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
