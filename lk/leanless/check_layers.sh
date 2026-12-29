#!/bin/bash
set -euo pipefail
k=$1
r=certs/regular
f="$r/$k"
# These are two ordinary, independently checked text streams.
do_one() {
    date -u
    if [[ "$1" == wphp ]]; then
        time bash leanless/stream_layers.sh "$k" wphp | "$r/verify" certs/large/S.rule certs/large/G.rule certs/wphp.goal /dev/stdin --wphp
    elif [[ "$1" == joint ]]; then
        xz -dc "$f/joint.goal.xz" > "$f/joint.goal"
        time bash leanless/stream_layers.sh "$k" joint | "$r/strict" "$f/joint.goal" /dev/stdin
    else
        exit 2
    fi
    date -u
}
do_one "$2"
