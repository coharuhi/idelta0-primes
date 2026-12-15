"""Run surface.read with equal free-variable bit masks sharing one immutable integer."""
import surface,sys
class Masks(list):
    def __init__(self,items):
        super().__init__(items)
        self.pool={}
    def append(self,value):
        super().append(self.pool.setdefault(value,value))
def verify(target,certificate):
    sys.setrecursionlimit(600000)
    surface.free=Masks(surface.free)
    goal,_,_,_=surface.read(target)
    _,n,k,m=surface.read(certificate,goal)
    print(f'OK  {n} inferences, {k} bounded inductions, {m} syntax declarations',flush=True)
    print('Distinct free variable masks',len(surface.free.pool), 'over',len(surface.free)-1,'interned expressions')
if __name__=='__main__':
    try:verify(*sys.argv[1:])
    except (ValueError,OSError) as exc:sys.exit(f'REJECT  {exc}')
