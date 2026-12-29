"""Check the pairing on the original (unmodified) input to the six-layer run."""
from collections import Counter
import sys

groups={}
with open(sys.argv[1],'rb') as f:
    assert f.readline()==b'0\n' and f.readline()==b'1\n'
    for k,line in enumerate(f,3):
        if line.startswith(b'wide '):
            args=tuple(map(int,line.split()[1:]))
            assert len(args)==9
            groups.setdefault(args[:5]+args[6:],[]).append((k,args[5]-1))
assert len(groups)==16
for key,v in groups.items():
    assert sorted(k for _,k in v)==[0,1]
    print(key,'(line, cap)',v)
print('Verified',len(groups),'pairs with identical remaining arguments.')
