"""Write the statement of a generated proof separately for checking against an independent spec."""
import write as W
def finish(path,p):
    seen={}
    def emit(i):
        if i<0:return -emit(-i)
        if i not in seen:
            k,*args=W.expr[i]
            ids=args if k=='v' else list(map(emit,args))
            seen[i]=len(seen)+1
            print(k,*ids,file=out)
        return seen[i]
    with open(path.removesuffix('.lk')+'.goal','w') as out:
        print('goal',emit(p.f),file=out)
    if p.ctx:raise ValueError([W.show(f,7) for f in p.ctx])
    W.finish(p)
    print(path,W.total_lines,len(W.expr),flush=True)
