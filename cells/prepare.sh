#!/usr/bin/env bash
# Assemble the optional literal proof kits in a new directory. No proof replay.
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
    echo "Usage: bash cells/prepare.sh NEW_DIRECTORY [CHECKOUT/certificates/expanded]" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "$1")
if [[ -e "$out" ]]; then echo "Choose a new directory" >&2; exit 2; fi
pin=1f16d750f772e81bcbc15d1ad899aba364896219
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if (( $# == 2 )); then
    data=$(realpath "$2")
else
    echo "Getting proof data at $pin"
    git init -q "$tmp/data"
    git -C "$tmp/data" remote add origin https://github.com/coharuhi/idelta0-primes.git
    git -C "$tmp/data" config remote.origin.promisor true
    git -C "$tmp/data" config remote.origin.partialclonefilter blob:none
    git -C "$tmp/data" fetch --no-tags --filter=blob:none --depth=1 origin "$pin"
    git -C "$tmp/data" checkout FETCH_HEAD -- certificates/expanded
    data="$tmp/data/certificates/expanded"
fi
(cd "$data" && sha256sum --strict -c "$root/proofs.sha256")
mkdir "$out"
cp -R "$root/Two-ranks" "$root/Moving-digit" "$out/"
# Only copy files named in the trusted manifests. Never execute code from data.
for kit in Two-ranks Moving-digit; do
    while read -r checksum path; do
        case "$path" in
            ./proofs/php/strict.zst)
                cat "$data/$kit/$path".part0{0..5} > "$out/$kit/$path" ;;
            *.zst) cp "$data/$kit/$path" "$out/$kit/$path" ;;
        esac
    done < "$root/$kit/SHA256SUMS"
done
cat "$data"/trees.tar.xz.part0{0..2} | tar -C "$out" --keep-old-files -xJf -
for kit in Two-ranks Moving-digit; do
    (cd "$out/$kit" && sha256sum --strict --quiet -c SHA256SUMS)
done
echo "Both kits assembled and verified in $out"
echo "No replay has been started."
