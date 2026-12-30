"""Specialize the scheduled collision proof at the constructed parameters."""
from scheduled_merge import main,scheduled
import sys


def tune(C,source,zones=False,outputs=False,factory=None):
    from tuning import Book,Tuning,consume,existential
    from short import W,at,inst,gen,gens,split,pair,pack,law,apply,wrap_ex,put,some,stats,suc
    b=Book(C.kit/'capacity.lk')
    f=factory(b) if factory else Tuning(b,zones,outputs)
    numeric=f.lemma()
    stats(f'one common solution of all {f.count} numerical conditions')
    X,H0,n=f.X,f.H0,f.n
    h,B,m=C.h,C.B,C.m
    def specialize(data):
        *info,known=split(data,9)
        threshold,top=info[5:7]
        positive,log=split(split(top)[0])
        frame=law(source,n,X,H0,positive,log,threshold)
        def inside(lh,lb,lm,result):
            above,uniform=split(result)
            numbers=inst(known,B,lb)
            current=uniform
            other=[]
            used=set()
            while current.f<0 and W.expr[-current.f][0]=='E':
                _,x,_=W.expr[-current.f]
                number=W.expr[x][1]
                if number in f.mapping:used.add(number)
                else:other.append(x)
                current=at(current,f.mapping.get(number,x))
            assert used==set(f.mapping)
            prove=apply(current,*split(numbers,f.count))
            with_tables=gens(other,prove)
            body=pack(above,numbers,with_tables)
            args=[(h,H0),(B,X),(m,suc(B))]
            return put(some(args,body.f),[(h,lh),(B,lb),(m,lm)],body)
        cases=wrap_ex(frame,[h,B,m],inside)
        return existential(f.witnesses,pack(*info,cases))
    return gen(n,consume(at(numeric,n),f.witnesses,specialize))


if __name__=='__main__':main(*sys.argv[1:],extend=scheduled,finalize=tune)
