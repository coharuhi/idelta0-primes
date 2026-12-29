"""Change the installed short counter's layer count in a scratch checkout.
The coefficient of H in the range exponent is 3/8 of the number of layers.
"""
from pathlib import Path
import sys
a=int(sys.argv[1])
assert 4<=a<=9
p=Path('leanless/orbit')
def change(name,*pairs):
    f=p/name
    s=f.read_text()
    for x,y in pairs:
        assert x in s,x
        s=s.replace(x,y)
    f.write_text(s)
depth=('depth=9 if short',f'depth={a} if short')
change('logspace.py',depth,('y=squares(x,6)',f'y=squares(x,{a-3})'),
    ('q=raise_squares(p,6)',f'q=raise_squares(p,{a-3})'),
    ('for k in range(9):',f'for k in range({a}):'),
    ('raise_squares(low,9)',f'raise_squares(low,{a})'))
change('weighted.py',depth)
change('claimcount.py',('y=repeat(mul,x,6)',f'y=repeat(mul,x,{a-3})'),
    ('power=192 if short',f'power={3*2**(a-3)} if short'))
change('counters.sh',('depth=9;',f'depth={a};'),('depth == 9',f'depth == {a}'))
