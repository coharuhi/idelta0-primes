"""Compatibility entry point. Regenerate all artifacts locally from source."""
import argparse
from pathlib import Path
import subprocess
import sys


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline', action='store_true', help='retained for compatibility, always offline')
    parser.parse_args()
    subprocess.run([sys.executable, Path(__file__).with_name('prove.py'), '--emit'], check=True)
