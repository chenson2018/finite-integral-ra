#!/usr/bin/env bash
# Regenerate the committed generated files into a temporary directory with the generator in
# `certgen/` (default settings) and check that the result is identical to the committed files.
# There are two checks, and both are run by default:
#   * the counts: the certificates under `Solution/Counts/Atoms<k>/S<s>N<n>/` of each type;
#   * the catalog: compute again the types of `certgen/catalog.json` that are enumerated, search
#     again for the certificates of representability, apply `certgen/literature.json` again,
#     compare the table of progress of `certgen/README.md`, and regenerate the catalog under
#     `Catalog/`, its proofs in `Solution/Catalog/` and `Solution/Theory/{RA79,Blocks,RA760,RA771,RA1048,RA1300}/`, and its
#     challenges and Comparator configs.
#
#   usage: scripts/check-regen.sh [--counts | --catalog] [types...]
#     --counts    check only the counts
#     --catalog   check only the catalog
#     types...    check only the counts of these types, e.g. scripts/check-regen.sh "5 0" "0 3"
set -euo pipefail
cd "$(dirname "$0")/.."
counts=1
catalog=1
types=()
for arg in "$@"; do
  case "$arg" in
    --counts) catalog=0 ;;
    --catalog) counts=0 ;;
    -*) echo "unknown option: $arg" >&2; exit 2 ;;
    *) types+=("$arg"); catalog=0 ;;
  esac
done
if [ $counts -eq 0 ] && [ $catalog -eq 0 ]; then
  echo "--catalog cannot be combined with --counts or with types" >&2
  exit 2
fi
if [ ${#types[@]} -eq 0 ] && [ $counts -eq 1 ]; then
  types=("0 0" "1 0" "0 1" "2 0" "1 1" "3 0" "0 2" "2 1" "4 0" "1 2" "3 1" "5 0" "0 3" "2 2" "4 1" "6 0")
fi
(cd certgen && cargo build --release --quiet)
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
status=0
for ty in ${types[@]+"${types[@]}"}; do
  set -- $ty
  k=$((1 + $1 + 2 * $2))
  dir="Solution/Counts/Atoms$k/S$1N$2"
  certgen/target/release/certgen gen "$1" "$2" "$tmp" > /dev/null
  if diff -r "$tmp/$dir" "$dir" > /dev/null; then
    echo "($1,$2): identical to $dir"
  else
    echo "($1,$2): DIFFERS from $dir"
    status=1
  fi
done
if [ $catalog -eq 1 ]; then
  cp certgen/catalog.json "$tmp/catalog.json"
  # the certificates in chunks are in files of their own, named in the catalog
  cp -r certgen/catalog.chunks "$tmp/catalog.chunks"
  cp certgen/schemes.json "$tmp/schemes.json"
  if certgen/target/release/certgen enumerate "$tmp/catalog.json" > /dev/null 2>&1; then
    echo "catalog enumeration: the computed types are as stored in certgen/catalog.json"
  else
    echo "catalog enumeration: the computed types DIFFER from certgen/catalog.json"
    status=1
  fi
  certgen/target/release/certgen certify --redo "$tmp/catalog.json" > /dev/null
  if cmp -s "$tmp/catalog.json" certgen/catalog.json &&
      diff -r "$tmp/catalog.chunks" certgen/catalog.chunks > /dev/null; then
    echo "catalog certificates: identical to certgen/catalog.json"
  else
    echo "catalog certificates: DIFFER from certgen/catalog.json"
    status=1
  fi
  if certgen/target/release/certgen literature "$tmp/catalog.json" > /dev/null 2>&1 &&
      cmp -s "$tmp/catalog.json" certgen/catalog.json &&
      diff -r "$tmp/catalog.chunks" certgen/catalog.chunks > /dev/null; then
    echo "catalog literature: identical to certgen/catalog.json"
  else
    echo "catalog literature: DIFFERS from certgen/catalog.json"
    status=1
  fi
  if certgen/target/release/certgen status "$tmp/catalog.json" |
      cmp -s - <(sed -n '/<!-- status:begin -->/,/<!-- status:end -->/p' certgen/README.md | sed '1d;$d'); then
    echo "catalog status: the table of certgen/README.md is up to date"
  else
    echo "catalog status: the table of certgen/README.md DIFFERS from the output of certgen status"
    status=1
  fi
  certgen/target/release/certgen catalog "$tmp" > /dev/null
  if diff -r "$tmp/Catalog" Catalog > /dev/null && cmp -s "$tmp/Catalog.lean" Catalog.lean; then
    echo "catalog: identical to Catalog"
  else
    echo "catalog: DIFFERS from Catalog"
    status=1
  fi
  if diff -r "$tmp/Solution/Catalog" Solution/Catalog > /dev/null &&
      cmp -s "$tmp/Solution/Catalog.lean" Solution/Catalog.lean; then
    echo "catalog proofs: identical to Solution/Catalog"
  else
    echo "catalog proofs: DIFFER from Solution/Catalog"
    status=1
  fi
  if certgen/target/release/certgen blocks .; then
    echo "catalog proofs: identical to the generated files in Solution/Theory/Blocks"
  else
    status=1
  fi
  if certgen/target/release/certgen ra760 .; then
    echo "catalog proofs: identical to the generated files in Solution/Theory/RA760"
  else
    status=1
  fi
  if certgen/target/release/certgen ra771 .; then
    echo "catalog proofs: identical to the generated files in Solution/Theory/RA771"
  else
    status=1
  fi
  if certgen/target/release/certgen ra1048 .; then
    echo "catalog proofs: identical to the generated files in Solution/Theory/RA1048"
  else
    status=1
  fi
  if certgen/target/release/certgen ra1300 .; then
    echo "catalog proofs: identical to the generated files in Solution/Theory/RA1300"
  else
    status=1
  fi
  # The catalog wrapper imports the RA79 proofs, which have their own generator.
  echo "catalog proofs: checking Solution/Theory/RA79"
  if ! certgen/target/release/certgen ra79 . 2> "$tmp/ra79.log"; then
    cat "$tmp/ra79.log" >&2
    status=1
  fi
  for dir in Challenges/Catalog comparator_configs/Catalog; do
    if diff -r "$tmp/$dir" "$dir" > /dev/null; then
      echo "catalog: identical to $dir"
    else
      echo "catalog: DIFFERS from $dir"
      status=1
    fi
  done
fi
exit $status
