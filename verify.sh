#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R certificates "$work/"
cd "$work/certificates"
for f in audit/verify verify_all_results verify_20_patterns check_tau3 check_m4_exact certify_theorem2_parts123 prove_NL3_k1_finish prove_case_L audit/plane_bridge independent_audit; do
  python3 -E "$f.py" | tee "$work/python.log"
  if [[ $f == prove_NL3_k1_finish ]]; then grep -Fqx "Total surviving (M, y, x) configurations in Case NL-3 (k=1): 0" "$work/python.log"; fi
done
case "${1:-quick}" in
quick) echo 'Python checks passed. Run bash verify.sh full for C++ and Lean.'; exit 0 ;;
full) ;;
*) echo 'Usage: bash verify.sh [quick|full]' >&2; exit 2 ;;
esac
for src in certify_claim1b_all test_positive_control prove_NL2_orbit dump_nl2_M verify_nl2_rest_indep audit/independent; do
  g++ -O3 -std=c++17 -pthread "$src.cpp" -o "$work/program"
  if [[ $src == dump_nl2_M ]]; then mv nl2_surviving_M.txt "$work/expected"; fi
  "$work/program" | tee "$work/out"
  case "$src" in
    certify_claim1b_all) grep -q 'ALL 11 cases: 0$' "$work/out" ;;
    prove_NL2_orbit) test "$(grep -c 'FULL_SOLS=0 ' "$work/out")" = 4 ;;
    dump_nl2_M) cmp <(LC_ALL=C sort "$work/expected") <(LC_ALL=C sort nl2_surviving_M.txt) ;;
    verify_nl2_rest_indep) grep -q 'EXTENDABLE SOLUTIONS = 0$' "$work/out" ;;
    audit/independent) test "$(grep -c 'equal=1$' "$work/out")" = 4 ;;
  esac
done
cd - >/dev/null
cp -R lean "$work/"
cd "$work/lean"
lake clean
LEAN_NUM_THREADS=4 lake build C26Lean C26Lean.AxiomAudit 2>&1 | tee "$work/lean.log"
python3 - "$work/lean.log" <<'PY'
from pathlib import Path
import re,sys
targets=set(re.findall(r"^#print axioms (\S+)",Path('C26Lean/AxiomAudit.lean').read_text(),re.M))
hits=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.search(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if m:
        if m[2] and set(m[2].split(', '))-{'propext','Classical.choice','Quot.sound'}: sys.exit(line)
        hits.add(m[1])
if len(hits)!=47 or {s.split('.')[-1] for s in targets}!={s.split('.')[-1] for s in hits}: sys.exit('Incomplete axiom audit')
print('47 axiom checks passed. Exactness in Lean remains conditional on Link13Classification.')
PY
