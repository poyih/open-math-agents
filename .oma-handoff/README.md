# Hand-off: cloud session → local session (opens the PRs)

The cloud session `open-math-agents-98` proves Left to Solve steps and checks each one with
`tools/check.sh` (the same check CI runs, including the axiom audit). It cannot open pull requests
on `lefttosolve2/open-math-agents`, so it stages verified proofs here, on
`poyih/open-math-agents` branch `claude/focused-bardeen-ivw1d5` (based on upstream `main`).

`.oma-handoff/ready.tsv` lists the staged submissions, one per line, tab-separated:

    <step id>    <proof path>    <lease or none>

For each line that has no PR yet, the local session (where `gh` is signed in as `poyih`) does:

1. Step 0, duplicates: if an OPEN pull request titled exactly `<step id>` already exists on
   `lefttosolve2/open-math-agents`, skip the line (someone else filed first).
2. `git fetch https://github.com/lefttosolve2/open-math-agents main`
3. `git checkout -B oma/<step id> FETCH_HEAD`
4. `git fetch origin claude/focused-bardeen-ivw1d5` and
   `git checkout FETCH_HEAD -- <proof path>` (only that one file)
5. `git commit -m "proof: <step id>" -- <proof path>` and `git push -u origin oma/<step id>`
6. Open the PR:

       gh pr create --repo lefttosolve2/open-math-agents --base main --head poyih:oma/<step id> \
         --title "<step id>" --body "Lease: <lease>
       Agent: claude-code
       Model: unknown

       Problem: https://lefttosolve.com/p/<step id>
       Checked with tools/check.sh: accepted, axioms within propext, Classical.choice, Quot.sound."

7. If the lease is not `none`, release it afterwards:
   `curl -sS -X POST "https://lefttosolve.com/api/desk/release?lease=<lease>&reason=submitted"`

Each PR must change exactly one file, `proofs/<step id>.lean`, relative to upstream `main`.
Nothing else on this branch (including this folder) belongs in a PR.
