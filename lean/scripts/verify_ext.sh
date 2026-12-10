#!/usr/bin/env bash
# Verification of the extension (ChallengeExt / SolutionExt). Unsandboxed runs need
# ALLOW_NO_SANDBOX=1 (bubblewrap absent). Writes logs/verify-ext-<UTC>/.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
ts="$(date -u +%Y%m%dT%H%M%SZ)"; ev="$root/logs/verify-ext-$ts"; mkdir -p "$ev"
summary="$ev/steps.tsv"; : > "$summary"; fail=0
run() { local n="$1"; shift; local t0=$(date +%s); "$@" > "$ev/$n.log" 2>&1; local rc=$?
  printf '%s\t%s\t%s\t%s\n' "$n" "$rc" "$(( $(date +%s) - t0 ))" "$*" >> "$summary"; [ $rc -eq 0 ] || fail=1; }
neg() { local n="$1" file="$2" old="$3" new="$4"; shift 4; local bak; bak="$(mktemp)"; cp "$file" "$bak"
  python3 - "$file" "$old" "$new" <<'PY'
import sys; p,o,n=sys.argv[1:]; s=open(p).read(); assert o in s, o; open(p,'w').write(s.replace(o,n,1))
PY
  local t0=$(date +%s); "$@" > "$ev/$n.log" 2>&1; local rc=$?; cp "$bak" "$file"; rm -f "$bak"
  printf '%s\t%s\t%s\t%s\n' "$n" "$rc" "$(( $(date +%s) - t0 ))" "negative control (must fail)" >> "$summary"
  [ $rc -ne 0 ] || fail=1; }
{ echo "date_utc=$(date -u +%FT%TZ)"; echo "git_head=$(git rev-parse HEAD)"; lean --version; } > "$ev/provenance.txt"
run 00-sources python3 scripts/check_sources.py "$root"
run 01-build lake build
run 01-build-challenge-ext lake build ChallengeExt
run 02-axioms-ext lake env lean scripts/axioms_ext.lean
run 02-axioms-ext-check sh -c "AXIOMS_FILE=scripts/axioms_ext.lean python3 scripts/check_axioms.py < '$ev/02-axioms-ext.log'"
if [ "${ALLOW_NO_SANDBOX:-0}" = 1 ]; then NS=--inadvisably-no-sandbox; else NS=; fi
run 03-comparator-main lake comparator --config comparator.json $NS
run 03-comparator-ext lake comparator --config comparator-ext.json $NS
run 06-comparator-ext-paranoid lake comparator --config comparator-ext.json --paranoid $NS
neg 08-negative-sorry-ext SolutionExt.lean "  _root_.SphereMidsets.lemma_7_1 hX hV hcirc hC hCV" "  sorry" \
  lake comparator --config comparator-ext.json $NS
neg 09-negative-definition-ext ChallengeExt.lean "  ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] (n : ℕ), 2 ≤ n → Nontrivial Y →" \
  "  ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] (n : ℕ), 3 ≤ n → Nontrivial Y →" \
  lake comparator --config comparator-ext.json $NS
cat "$summary"; echo "evidence: $ev"; exit $fail
