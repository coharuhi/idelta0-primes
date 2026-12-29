"""Join the two request theorems by ordinary LK. No new symbol is
introduced for the previous graph. Both are proofs using just free R."""
from request import *
from leanless.fastsum import change
import inst

def names(n):return [V(j) for j in range(8192) if W.masks[abs(n)] & (1<<j)]
def closef(p):return gens(names(p.f),p)

def renamer(files,low=3200):
    # Outer bound variables must be fresh for the inner graph.
    vs=set()
    for path in files:
        with open(path) as src:
            for line in src:
                if line.startswith('v '):vs.add(int(line.split()[1]))
    assert len(vs)<1670
    table={j:low+i for i,j in enumerate(sorted(vs))}
    return table.__getitem__

def endpoints(p):
    _,a,b=W.expr[p.f]
    return -a,b

def dest(p):
    return endpoints(proj(p,0))[1]

def source(p):
    return endpoints(proj(p,0))[0]

def attach(directory,rename=None):
    raw=inst.copy('req',R,directory=directory)
    print('read inner',W.total_lines,flush=True)
    m=V(1905)
    vs=[1550,1560,1900,1902,1903,1904,1905,1930,3779]
    def specialize(x,y,b):
        return at(template,m,y,x,b)
    chart=at(raw,*[V(i) for i in vs])
    template=gens([V(i) for i in [1550,1560,1930,3779]],chart)
    graph=endpoints(proj(hyp(source(chart)),0))[1]
    @cache
    def column(x,y):
        return W.sub(W.sub(W.sub(graph,V(1550),m),V(1560),y),V(1930),x)
    if rename is None:rename=renamer([directory/'outer.lk'])
    alpha=lambda i:V(rename(i))
    upper=inst.copy('outer',column,rename,directory=directory)
    xs=[1550,1560,1900,1902,1903,1904,1905,3779]
    unpacked=at(upper,*map(alpha,xs))
    f=dest(unpacked)
    print('outer with ordinary substitution',size(f),W.total_lines,flush=True)
    # The last 3 fresh names at the bottom of the outer game are its
    # challenge variables. Determine them from the original declarations.
    with open(directory/'outer.goal') as src:
        last=max(int(s.split()[1]) for s in src if s.startswith('v ') and 5100<=int(s.split()[1])<7000)
    x,y,b=map(alpha,range(last-2,last+1))
    oracle=specialize(x,y,b)
    old,new=source(oracle),dest(oracle)
    assert old==iff(bit(b),column(x,y))
    @cache
    def travel(k):
        if k<0:return -travel(-k)
        if k==old:return new
        if k==-old:return -new
        op,*a=W.expr[k]
        if op=='v':return k
        return W.syntax(op,*map(travel,a))
    target=travel(f)
    print('after single request graft',size(target),flush=True)
    assert size(target)[0]==2 and f!=target
    both={(old,new):forward(oracle,hyp(old)),(new,old):backward(oracle,hyp(new))}
    either=iffproof(f,target,change(hyp(f),target,both),change(hyp(target),f,both))
    return join(unpacked,either),rename,column


def main():
    from leanless.orbit import packed
    packed.install()
    sys.setrecursionlimit(50000)
    setup(sys.argv[1])
    W.out.name=sys.argv[1]
    W.subst_lemma=cache(W.subst_lemma)
    p,_,_=attach(Path(sys.argv[2]))
    print('join',size(source(p)),size(dest(p)),W.total_lines,len(W.expr),flush=True)
    W.finish(closef(p))

if __name__=='__main__':main()
