"""Restore the certificates from pinned Git data, checking compressed and plain bytes."""
import argparse
import hashlib
import io
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ARCHIVE = '38eb9c277adae435db4aba890c5e99cdf3a54ae1'
REPOSITORY = 'https://github.com/coharuhi/idelta0-primes.git'
CERTS = ROOT / 'certs'


def check(path, expected):
    with path.open('rb') as f:
        digest = hashlib.file_digest(f, 'sha256').hexdigest()
    if digest != expected:
        raise ValueError(f'SHA-256 mismatch for {path} (got {digest})')


def archive_repository(tmp, offline):
    """Use existing Git objects when available. Never change the user's refs."""
    if shutil.which('git') is None:
        raise SystemExit('Install Git to retrieve the compressed certificate data.')
    found = subprocess.run(['git', 'cat-file', '-e', ARCHIVE + ':lk/packed'],
                           cwd=ROOT, stderr=subprocess.DEVNULL)
    if found.returncode == 0:
        return ROOT
    if offline:
        raise SystemExit('Missing certificate history. Use a full clone or omit --offline.')
    print('Fetching certificate data from', REPOSITORY, 'at', ARCHIVE, flush=True)
    repo = tmp / 'archive.git'
    subprocess.run(['git', 'init', '-q', '--bare', repo], check=True)
    subprocess.run(['git', 'fetch', '-q', '--no-tags', '--depth=1', REPOSITORY, ARCHIVE],
                   cwd=repo, check=True)
    return repo


def compressed_bytes(repo, parts):
    """Check each piece before joining it. Only the compressed bytes stay in memory."""
    data = io.BytesIO()
    for name, digest in parts:
        obj = f'{ARCHIVE}:lk/packed/{name}'
        piece = subprocess.check_output(['git', 'cat-file', 'blob', obj], cwd=repo)
        if hashlib.sha256(piece).hexdigest() != digest:
            raise ValueError(f'SHA-256 mismatch for {name}')
        data.write(piece)
    data.seek(0)
    return data


def expand(data, dest, decoder):
    with lzma.open(data, 'rb') as src, dest.open('xb') as out:
        if dest.suffix == '.changes':
            shutil.copyfileobj(src, out)
            return
        with subprocess.Popen([decoder, 'unpack'], stdin=subprocess.PIPE, stdout=out) as proc:
            with proc.stdin:
                shutil.copyfileobj(src, proc.stdin)
            if proc.wait():
                raise RuntimeError(f'Could not decode {dest.name}')


def unpack_wphp(directory, base, changes, dest):
    """Undo the lossless differencing used to store two related text files."""
    relay = directory / 'relay'
    subprocess.run(['g++', '-O3', '-std=c++17', ROOT / 'relay.cpp', '-o', relay], check=True)
    with dest.open('xb') as out:
        subprocess.run([relay, 'unpack', base, changes], stdout=out, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline', action='store_true',
                        help='require local certificate data and disable Git network access')
    args = parser.parse_args()
    if args.offline:
        # Even a partial clone may try to fetch a missing object on demand.
        os.environ['GIT_NO_LAZY_FETCH'] = '1'
        os.environ['GIT_ALLOW_PROTOCOL'] = ''

    hashes = {}
    for line in (ROOT / 'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        hashes[ROOT / name] = digest

    parts = {}
    for line in (ROOT / 'PACKED.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        target = CERTS / name.split('.xz')[0]
        parts.setdefault(target, []).append((name, digest))

    # Process the WPHP delta only after verifying both of its inputs.
    wphp = CERTS / 'wphp.lk'
    parts[wphp] = []
    with tempfile.TemporaryDirectory(dir=CERTS) as tmp:
        work = Path(tmp)
        decoder = work / 'columns'
        repo = None
        for target, pieces in parts.items():
            if target.exists():
                check(target, hashes[target])
            else:
                stage = work / target.name
                if target == wphp:
                    unpack_wphp(work, CERTS / 'unbounded.lk', CERTS / 'doubling.changes', stage)
                else:
                    if repo is None:
                        repo = archive_repository(work, args.offline)
                    if target.suffix == '.lk' and not decoder.exists():
                        subprocess.run(['g++', '-O3', '-std=c++17', ROOT / 'columns.cpp',
                                        '-o', decoder], check=True)
                    expand(compressed_bytes(repo, sorted(pieces)), stage, decoder)
                check(stage, hashes[target])
                # Publish only a complete file and never replace an existing one.
                target.hardlink_to(stage)
            print('SHA-256 verified', target.name, flush=True)


if __name__ == '__main__':
    main()
