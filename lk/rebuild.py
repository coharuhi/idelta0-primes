"""Reproduce the prime derivation from its proof inputs in an empty directory.

Without --full only the new reduction is generated. The large input for --full
is a previous, closed WPHP proof. Pass it directly with --doubling, or restore
the identical bytes from the bundled lossless difference file. No difference
file or proof writer is consulted during verification of the final result.
"""
import argparse,hashlib,shutil,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
inputs=['log_total_full','log_rules_full','restrict','product_step']
base_hash='1c93db734e46194b5c90fc2580823e20dec72161e42a2633bb80f37a43f126ab'
expected={
    'argument.lk':'5e89cb57f25c6d4779c5c7563eabb880362b1aebdf1645128697dff68a962a02',
    'argument.goal':'04fa85be94929cf15640b2fabec0e14541b219fe568e48f214aa07b9bf6728a7',
    'implication.lk':'7d338ea99b6f35014c17e81b7877a58ca57df2c982910ffa7aa3bd2301b50945',
    'implication.goal':'ecf929b0daaf1f50d8b681486e9e4c017f2c1770dd443bd5f33165701184e79a',
    'route.lk':'07e839e8b32ebce693b1b238f3dcc07a2726db15daffe6b20930db6ecf864e78',
    'route.goal':'c0d0fb21bab545479801424fd06b7e9378f6c149b4832ffce06fc6e5f0fee828',
    'unbounded.lk':'a20f253b8230c24468a6a4a5fe2fe2f85a09fec747948f3c34b0b43ef2018e5b',
    'unbounded.goal':'91eb208f251cfac3dc4765e8e6bf7cc4714606b35c33c4f525779c2c3f66dd5b'
}
def compare(path,want):
    with path.open('rb') as f:actual=hashlib.file_digest(f,'sha256').hexdigest()
    if actual!=want:raise ValueError(f'{path} hash mismatch {actual}')
    print('SHA-256 verified',path.name,actual,flush=True)
def restore(d,full):
    runner=d/'relay'
    subprocess.run(['g++','-O3','-std=c++17',root/'relay.cpp','-o',runner],check=True)
    path=d/'doubling_full.lk'
    with path.open('xb') as out:
        subprocess.run([runner,'unpack',full,root/'certs/doubling.changes'],check=True,stdout=out)
    return path
def reproduce(d,args):
    certs=d/'certs'
    certs.mkdir()
    for path in [*root.glob('*.py'),root/'spare']:
        shutil.copyfile(path,d/path.name)
    for s in inputs:
        for ext in ('.goal','.lk'):
            filename=s+ext
            shutil.copyfile(root/'certs'/filename,certs/filename)
    def generate(stem,script,*additional):
        subprocess.run([sys.executable,script,'certs/'+stem+'.lk',*additional],cwd=d,check=True)
        for ext in ('.goal','.lk'):
            file=stem+ext
            compare(certs/file,expected[file])
    generate('argument','generate.py')
    generate('implication','instantiate.py')
    if not args.full:return
    base=args.doubling.resolve() if args.doubling else restore(d,args.proof.resolve())
    compare(base,base_hash)
    generate('route','concrete.py',base)
    if not args.doubling and not args.output:base.unlink()
    subprocess.run([sys.executable,'assemble.py','certs/route.lk','certs/unbounded.lk'],cwd=d,check=True)
    for name in ('unbounded.lk','unbounded.goal'):compare(certs/name,expected[name])
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='also rebuild the specialized WPHP proof and the closed result')
    parser.add_argument('--doubling',type=Path,help='use an existing, original doubling_full.lk as input')
    parser.add_argument('--proof',type=Path,default=root/'certs/unbounded.lk',help='base for bundled lossless differences')
    parser.add_argument('--output',type=Path,help='keep artifacts in a new directory')
    args=parser.parse_args()
    if args.doubling:args.full=True
    if args.output:
        args.output.mkdir()
        return reproduce(args.output.resolve(),args)
    with tempfile.TemporaryDirectory() as d:reproduce(Path(d),args)
if __name__=='__main__':main()

