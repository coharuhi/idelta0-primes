"""Find the interface between the existing sources and the changed tree proof."""
from pathlib import Path
import build,sys,os
from graphlib import TopologicalSorter

ROOT='doubling/doubling_full'
changed={'summation/rootavg','passes/fixedrate','periods/plan175'}
lemmas,choices=build.read_theories()
deps=build.dependencies(lemmas,[ROOT])
sequence=list(TopologicalSorter(deps).static_order())
for name in sequence:
    if changed.intersection(deps[name]):changed.add(name)
outer=set()
for k in changed:
    if k not in ('summation/rootavg','passes/fixedrate'):
        outer.update(set(deps[k])-changed)
work=Path(os.environ.get('ORBIT_WORK','/tmp/lk6/orbit')).resolve()
if __name__=='__main__':
    print(len(changed),len(outer),len(build.dependencies(lemmas,outer)))
    if 'base' in sys.argv:
        work.mkdir(parents=True,exist_ok=True)
        build.build(sorted(outer),work)
    else:print(' '.join(sorted(outer)))
