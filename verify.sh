#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
case "$(lean --version)" in
  *"version 4.19.0,"*) ;;
  *) echo 'Use the version pinned in lean-toolchain (4.19.0).' >&2; exit 1;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
lean -DwarningAsError=true -o "$work/DualityObstruction.olean" DualityObstruction.lean
lean -DwarningAsError=true --run Replay.lean
