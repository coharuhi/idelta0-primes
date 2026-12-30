"""Rebuild the earlier ordinary LK proofs for the binary polynomial domain."""
from pathlib import Path
import sys


def prepare(folder):
    root=Path(__file__).resolve().parents[2]/'lk'
    sys.path.insert(0,str(root))
    import build
    folder=Path(folder).resolve()/'poly'
    folder.mkdir()
    lemmas,chapters=build.read_theories()
    names=['binaryring','leading','adddegree','muldegree','factorbound','domainlaws',
           'divisionpoly','uniqueqr']
    if '--primary' in sys.argv:
        names=['divisorblock',*(k.split('/')[1] for k in lemmas['binary/divisorblock'].inputs)]
    build.build(['binary/'+k for k in names],folder,jobs=2)
    imports=folder/'imports'
    imports.mkdir()
    for name,p in (build.sources()|chapters['binary']).items():(imports/name).symlink_to(p)
    (imports/'certs').symlink_to(folder/'binary',target_is_directory=True)


if __name__=='__main__':prepare(sys.argv[1])
