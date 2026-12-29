#!/bin/bash
# Use from anywhere, with the path to one extracted proof directory.
# Inspect its wphp.goal first. This path uses no native C++ helper.
set -euo pipefail
ulimit -s 262144
here=$(cd "$(dirname "$0")" && pwd)
kit=$(realpath "${1:?pass an extracted WPHP proof directory}")
case ${2:-multiset} in
  multiset) sets=false ;;
  set) sets=true ;;
  text) exec java -XX:ActiveProcessorCount=1 -Xmx96m "$here/Expand.java" "$kit/proof" ;;
  *) echo 'usage: bash jdk-replay.sh DIR [multiset|set|text]' >&2;exit 2 ;;
esac
java -XX:ActiveProcessorCount=1 -Xmx96m "$here/Expand.java" "$kit/proof" |
    java -Dsets="$sets" -XX:ActiveProcessorCount=2 -XX:+UseSerialGC \
      -XX:NewSize=64m -XX:MaxNewSize=96m -Xss128m -Xmx2700m \
      "$here/Replay.java" "$kit/wphp.goal" /dev/stdin
