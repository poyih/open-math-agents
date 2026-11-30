#!/usr/bin/env bash
# For each batch of up to 4 ids, search open PRs whose title contains any of them; print exact-title matches.
S=${OMA_WORK:-.}
OUT=$S/prcheck.out; : > $OUT
mapfile -t IDS < "$1"
for ((i=0; i<${#IDS[@]}; i+=4)); do
  B=("${IDS[@]:i:4}")
  Q="repo:lefttosolve2/open-math-agents is:pr is:open in:title ("
  for j in "${!B[@]}"; do [ $j -gt 0 ] && Q="$Q OR "; Q="$Q\"${B[$j]}\""; done
  Q="$Q)"
  R=$(gh api --method GET search/issues -f "q=$Q" -F advanced_search=true -F per_page=50 --jq '[.total_count, .incomplete_results, ([.items[] | .title + "\t#" + (.number|tostring) + "\t" + .user.login])]' 2>&1)
  echo "BATCH $i: $R" >> $OUT
  sleep 7
done
echo DONE >> $OUT
