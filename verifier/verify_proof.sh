#!/usr/bin/env bash
set -euo pipefail

# Independent Proof Checker for C2Prop Phase 1.
# Usage: verify_proof.sh <bundle_dir> <lean_lib_dir> <proof.lean>
#
# Guarantees:
# 1. Verifies SHA-256 hashes of source.c, Spec.lean, Generated.lean, and lean/C2Prop/*.lean.
# 2. Runs Lean in a fresh, isolated temporary directory (never mutating trusted inputs).
# 3. Checks exact type agreement against C2Prop.Generated.obligation (VERIFIED)
#    or ¬ C2Prop.Generated.obligation (REFUTED) using a verifier-owned Checker.lean harness.
# 4. Audits `#print axioms` output and rejects sorryAx or any unauthorized axiom.
# 5. Outputs exactly one authoritative verdict line: STATUS: VERIFIED | REFUTED | UNKNOWN

if [[ $# -ne 3 ]]; then
  echo "Usage: $0 <bundle_dir> <lean_lib_dir> <proof.lean>" >&2
  exit 2
fi

BUNDLE_DIR="$(realpath "$1")"
LEAN_LIB_DIR="$(realpath "$2")"
PROOF_FILE="$(realpath "$3")"
MANIFEST="$BUNDLE_DIR/manifest.json"

export PATH="$HOME/.elan/bin:$PATH"

fail_unknown() {
  echo "REASON: $1" >&2
  echo "STATUS: UNKNOWN"
  exit 1
}

if [[ ! -f "$MANIFEST" ]]; then
  fail_unknown "Missing manifest.json in bundle directory: $BUNDLE_DIR"
fi
if [[ ! -f "$PROOF_FILE" ]]; then
  fail_unknown "Proof file not found: $PROOF_FILE"
fi
if ! command -v jq >/dev/null 2>&1; then
  fail_unknown "jq is required by independent verifier"
fi
if ! command -v lean >/dev/null 2>&1; then
  fail_unknown "lean is not available in PATH"
fi

# 1. Verify pinned toolchain matches manifest.
EXPECTED_TOOLCHAIN="$(jq -r '.lean_toolchain' "$MANIFEST")"
ACTUAL_TOOLCHAIN="$(tr -d '[:space:]' < "$LEAN_LIB_DIR/lean-toolchain")"
if [[ "$EXPECTED_TOOLCHAIN" != "$ACTUAL_TOOLCHAIN" ]]; then
  fail_unknown "Lean toolchain mismatch: manifest=$EXPECTED_TOOLCHAIN lib=$ACTUAL_TOOLCHAIN"
fi

# 2. Verify SHA-256 integrity of bundle files.
for file in Spec.lean Generated.lean; do
  EXPECTED_HASH="$(jq -r --arg f "$file" '.bundle_hashes[$f] // empty' "$MANIFEST")"
  if [[ -z "$EXPECTED_HASH" || ! -f "$BUNDLE_DIR/$file" ]]; then
    fail_unknown "Missing trusted bundle file or hash: $file"
  fi
done
if jq -e '.bundle_hashes["source.c"]' "$MANIFEST" >/dev/null 2>&1; then
  :
elif jq -e '.bundle_hashes["source.cpp"]' "$MANIFEST" >/dev/null 2>&1; then
  :
elif jq -e '.bundle_hashes["orig.c"] and .bundle_hashes["opt.c"]' "$MANIFEST" >/dev/null 2>&1; then
  :
else
  fail_unknown "Manifest missing source.c / source.cpp (or orig.c + opt.c)"
fi
while IFS=$'\t' read -r file expected_hash; do
  if [[ ! -f "$BUNDLE_DIR/$file" ]]; then
    fail_unknown "Missing trusted bundle file: $file"
  fi
  actual_hash="$(sha256sum "$BUNDLE_DIR/$file" | awk '{print $1}')"
  if [[ "$expected_hash" != "$actual_hash" ]]; then
    fail_unknown "Integrity violation: SHA-256 mismatch for bundle/$file"
  fi
done < <(jq -r '.bundle_hashes | to_entries[] | "\(.key)\t\(.value)"' "$MANIFEST")

# 3. Verify SHA-256 integrity of semantic library files.
while IFS=$'\t' read -r rel expected_hash; do
  if [[ ! -f "$LEAN_LIB_DIR/$rel" ]]; then
    fail_unknown "Missing semantic library file: $rel"
  fi
  actual_hash="$(sha256sum "$LEAN_LIB_DIR/$rel" | awk '{print $1}')"
  if [[ "$expected_hash" != "$actual_hash" ]]; then
    fail_unknown "Integrity violation: SHA-256 mismatch for lean/$rel"
  fi
done < <(jq -r '.semantic_lib_hashes | to_entries[] | "\(.key)\t\(.value)"' "$MANIFEST")

# 4. Defense-in-depth static scan on untrusted Proof.lean for obvious escape hatches.
if grep -Eq '\b(sorry|admit|axiom|unsafe|implemented_by|extern)\b' "$PROOF_FILE"; then
  fail_unknown "Proof.lean contains disallowed keyword (sorry/admit/axiom/unsafe/implemented_by/extern)"
fi

# 5. Prepare clean, isolated temporary verification workspace.
WORKDIR="$(mktemp -d /tmp/c2prop_verify_XXXXXX)"
trap 'rm -rf "$WORKDIR"' EXIT

cp "$LEAN_LIB_DIR/lean-toolchain" "$WORKDIR/lean-toolchain"
cp -r "$LEAN_LIB_DIR/C2Prop" "$WORKDIR/C2Prop"
cp "$LEAN_LIB_DIR/C2Prop.lean" "$WORKDIR/C2Prop.lean"
cp "$BUNDLE_DIR/Spec.lean" "$WORKDIR/Spec.lean"
cp "$BUNDLE_DIR/Generated.lean" "$WORKDIR/Generated.lean"
cp "$PROOF_FILE" "$WORKDIR/Proof.lean"

cat > "$WORKDIR/lakefile.toml" << 'EOF'
name = "c2prop_verify"
version = "0.1.0"
defaultTargets = ["Checker"]

[[lean_lib]]
name = "C2Prop"

[[lean_lib]]
name = "Spec"

[[lean_lib]]
name = "Generated"

[[lean_lib]]
name = "Proof"

[[lean_lib]]
name = "Checker"
EOF

# Detect whether Proof.lean claims `verified` or `refuted`.
HAS_VERIFIED=0
HAS_REFUTED=0
if grep -Eq '^[[:space:]]*(theorem|lemma|def)[[:space:]]+verified\b' "$PROOF_FILE"; then
  HAS_VERIFIED=1
fi
if grep -Eq '^[[:space:]]*(theorem|lemma|def)[[:space:]]+refuted\b' "$PROOF_FILE"; then
  HAS_REFUTED=1
fi

if [[ "$HAS_VERIFIED" -eq 1 && "$HAS_REFUTED" -eq 1 ]]; then
  fail_unknown "Proof.lean declares both 'verified' and 'refuted'; submit one claim per proof"
fi
if [[ "$HAS_VERIFIED" -eq 0 && "$HAS_REFUTED" -eq 0 ]]; then
  fail_unknown "Proof.lean must declare either 'theorem verified : C2Prop.Generated.obligation' or 'theorem refuted : ¬ C2Prop.Generated.obligation'"
fi

if [[ "$HAS_VERIFIED" -eq 1 ]]; then
  VERDICT="VERIFIED"
  TARGET_TYPE="C2Prop.Generated.obligation"
  TARGET_NAME="verified"
else
  VERDICT="REFUTED"
  TARGET_TYPE="¬ C2Prop.Generated.obligation"
  TARGET_NAME="refuted"
fi

# Verifier-owned Checker.lean enforces exact type match & prints transitive axioms.
cat > "$WORKDIR/Checker.lean" << EOF
import Generated
import Proof

theorem __c2prop_checked_target : ${TARGET_TYPE} := ${TARGET_NAME}

#print axioms __c2prop_checked_target
EOF

# 6. Build inside isolated temp directory using pinned Lean toolchain.
cd "$WORKDIR"
BUILD_OUT=""
if ! BUILD_OUT="$(lake build Checker 2>&1)"; then
  echo "$BUILD_OUT" >&2
  fail_unknown "Lean kernel rejected Proof.lean or Checker.lean"
fi

# 7. Audit exact transitive axioms reported by Lean kernel.
AXIOM_LINE="$(printf '%s\n' "$BUILD_OUT" | grep -E "['\"]?__c2prop_checked_target['\"]? (depends on axioms:|does not depend on any axioms)" || true)"

if [[ -z "$AXIOM_LINE" ]]; then
  echo "$BUILD_OUT" >&2
  fail_unknown "Could not find Lean axiom audit line for __c2prop_checked_target"
fi

if [[ "$AXIOM_LINE" == *"does not depend on any axioms"* ]]; then
  echo "AXIOMS: none"
elif [[ "$AXIOM_LINE" == *"depends on axioms:"* ]]; then
  # Extract bracketed list e.g. [propext, Quot.sound]
  RAW_LIST="$(printf '%s\n' "$AXIOM_LINE" | sed -E 's/.*\[(.*)\].*/\1/')"
  IFS=',' read -ra AXIOMS <<< "$RAW_LIST"
  for ax in "${AXIOMS[@]}"; do
    trimmed="$(echo "$ax" | tr -d '[:space:]')"
    case "$trimmed" in
      propext|Classical.choice|Quot.sound)
        ;;
      *)
        echo "AXIOM_AUDIT: $AXIOM_LINE" >&2
        fail_unknown "Unauthorized axiom detected: $trimmed"
        ;;
    esac
  done
  echo "AXIOMS: [$RAW_LIST]"
else
  fail_unknown "Unexpected axiom audit output: $AXIOM_LINE"
fi

echo "TOOLCHAIN: $ACTUAL_TOOLCHAIN"
echo "STATUS: $VERDICT"
exit 0
