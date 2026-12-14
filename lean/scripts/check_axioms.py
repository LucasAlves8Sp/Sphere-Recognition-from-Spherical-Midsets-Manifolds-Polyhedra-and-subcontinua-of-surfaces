#!/usr/bin/env python3
"""Check the output of `lake env lean <axioms file>` (stdin) against the axioms file.

Usage: python3 scripts/check_axioms.py [axioms file, default scripts/axioms.lean] < log

Fails unless (1) the log reports every declaration named by a `#print axioms` line of the axioms
file exactly once, and no other declaration; (2) each depends only on propext, Quot.sound and
Classical.choice; (3) the log contains no Lean error."""
import collections, re, sys
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
path = sys.argv[1] if len(sys.argv) > 1 else "scripts/axioms.lean"
expected = [l.split()[2] for l in open(path, encoding="utf-8") if l.startswith("#print axioms")]
text = sys.stdin.read()
seen, bad = collections.Counter(), []
# \S+ (not [^']+): declaration names may end in a prime, e.g. 'foo'' depends on axioms: [...]
for m in re.finditer(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
    seen[m.group(1)] += 1
    axs = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
    if not axs <= ALLOWED:
        bad.append((m.group(1), sorted(axs - ALLOWED)))
errors = []
exp = collections.Counter(expected)
for d, k in exp.items():
    if k > 1: errors.append(f"duplicate #print axioms line for {d}")
for d in exp:
    if seen[d] == 0: errors.append(f"missing from log: {d}")
    elif seen[d] > 1: errors.append(f"reported {seen[d]} times: {d}")
for d in seen:
    if d not in exp: errors.append(f"unexpected declaration in log: {d}")
if re.search(r"(^|\n)[^\n]*error:", text): errors.append("the Lean log contains an error")
for d, a in bad: errors.append(f"FORBIDDEN AXIOMS in {d}: {a}")
print(f"declarations audited: {sum(1 for d in exp if seen[d])} of {len(exp)} expected")
for e in errors: print(e)
if errors: sys.exit(1)
print("every expected declaration reported exactly once, using only propext, Quot.sound, Classical.choice")
