"""Restore the proof streams from Git and check their SHA-256 digests."""
import hashlib
import io
import lzma
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PACKED = ROOT / 'packed'
CERTS = ROOT / 'certs'


def check(path, expected):
    with path.open('rb') as f:
        digest = hashlib.file_digest(f, 'sha256').hexdigest()
    if digest != expected:
        raise ValueError(f'SHA-256 mismatch for {path} (got {digest})')


def expand(parts, dest, decoder):
    # The largest xz stream is split for transport. Only the compressed
    # bytes are joined in memory. The text goes straight to a staged file.
    data = io.BytesIO(b''.join(p.read_bytes() for p in parts))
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
    hashes = {}
    for line in (ROOT / 'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        hashes[ROOT / name] = digest

    parts = {}
    for path, digest in sorted(hashes.items()):
        if path.parent == PACKED:
            check(path, digest)
            name = path.name.split('.xz')[0]
            parts.setdefault(CERTS / name, []).append(path)

    with tempfile.TemporaryDirectory(dir=CERTS) as tmp:
        decoder = Path(tmp) / 'columns'
        # Both inputs must already be restored and verified before applying the delta.
        wphp = CERTS / 'wphp.lk'
        parts[wphp] = []
        for target, pieces in parts.items():
            if not target.exists():
                if target != wphp and target.suffix == '.lk' and not decoder.exists():
                    subprocess.run(['g++', '-O3', '-std=c++17', ROOT / 'columns.cpp',
                                    '-o', decoder], check=True)
                stage = Path(tmp) / target.name
                if target == wphp:
                    unpack_wphp(Path(tmp), CERTS / 'unbounded.lk', CERTS / 'doubling.changes', stage)
                else:
                    expand(pieces, stage, decoder)
                check(stage, hashes[target])
                # Publish only a complete file and never replace an existing one.
                target.hardlink_to(stage)
            else:
                check(target, hashes[target])
            print('SHA-256 verified', target.name, flush=True)


if __name__ == '__main__':
    main()
