#!/usr/bin/env bash
# Lean elaboration can execute code. Give the existing checker a private network,
# a clean environment and only read-only inputs plus a disposable filesystem.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
prefix="$(cd "$2" && lean --print-prefix)"
exec timeout -k 5s 300s bwrap --unshare-all --die-with-parent --new-session \
  --clearenv --setenv HOME /tmp/home --setenv PATH /toolchain/bin:/tools:/usr/bin:/bin \
  --setenv LC_ALL C.UTF-8 --setenv LEAN_NUM_THREADS 3 \
  --ro-bind /usr /usr --ro-bind /bin /bin --ro-bind /lib /lib --ro-bind-try /lib64 /lib64 \
  --proc /proc --dev /dev --tmpfs /tmp --dir /tmp/home --chdir /tmp \
  --ro-bind "$(realpath "$(command -v awk)")" /tools/awk \
  --ro-bind "$prefix" /toolchain --ro-bind "$root/verifier/verify_proof.sh" /verify.sh \
  --ro-bind "$1" /bundle --ro-bind "$2" /lean --ro-bind "$3" /Proof.lean \
  /bin/bash /verify.sh /bundle /lean /Proof.lean
