"""Compatibility entry point for the prime reduction and the full source build."""
import argparse
from pathlib import Path
import subprocess
import sys


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='include the WPHP proof and its specialization')
    args = parser.parse_args()
    stage = 'all' if args.full else 'reduction'
    subprocess.run([sys.executable, Path(__file__).with_name('prove.py'), stage], check=True)
