"""Only the original, free binary relation and the pigeonhole bound occur."""
from audit import Syntax
from pathlib import Path
import sys


def statement(a):
    n,x,z,y=a.variables(141,4)
    d=a.double(n)
    total=a.every(x,d,a.some(y,n,a.rel(x,y)))
    hit=a.conj(a.rel(x,y),a.rel(z,y),-a.eq(x,z))
    collision=a.some(x,d,a.some(z,d,a.some(y,n,hit)))
    return a.close([n],[a.lt(a.zero,n),total],collision)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=Path(__file__).resolve().parents[2]/'lk/certs/wphp.goal'
    assert a.read(sys.argv[1])==statement(a)==a.read(target)
    print('Exact free-relation WPHP goal, with no other assumptions.')
