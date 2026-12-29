#!/bin/bash
set -eo pipefail
date -u
bash leanless/write3.sh
date -u
time bash leanless/combine3.sh
date -u
bash leanless/check3.sh
