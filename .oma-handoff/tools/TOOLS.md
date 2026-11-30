# Tools used for the H2 / H4 proofs (catyeo18 reduction)

Reduction: `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R2.lean` (window
branch-and-bound search). H1 and H3 were proved by another contributor (pull requests 103001 and
102167); H2 and H4 were submitted as lefttosolve2/open-math-agents#154950 and #154962.

## Pipeline

1. **Engine source.** The proof of H1 (pull request 103001) generalises the reduction's search with
   `mustIn` / `mustOut` lists and proves it sound (`chunk_sound`). Fetch it:

       git fetch https://github.com/lefttosolve2/open-math-agents refs/pull/103001/head
       git show FETCH_HEAD:proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R2.H1.lean > H1proof.lean

   Lines 1 to 1812 (Sections 1 to 7) are generic; everything after is H1's case data.

2. **Does the branch close?** `engine_chunker.lean` is Section 1 of that file (computable search,
   `private` removed) plus a step-counting copy `searchC`, a chunk planner `explore`/`plan` and a
   printer `emit`. In a formal-conjectures checkout: `lake env lean engine_chunker.lean`.
   - `#eval root mustIn mustOut 400` returns `(closes?, steps)`. H2: `(true, 256040)`; H4:
     `(true, 245487)`. Fuel 77 is too small for a single unchunked call; use 400.
   - `#eval emit mustIn mustOut 8000` prints the chunk data (`x_h2_k`, `q_h2_k`), the chunk
     theorems `c_h2_k` (each `decide +kernel`) and the `have d_k ...` composition. The names are
     hard-coded with `h2`; for another branch rename them, e.g.
     `sed 's/x_h2_/x_h4_/g; s/q_h2_/q_h4_/g; s/c_h2_/c_h4_/g; s/mustIn_h2/mustIn_h4/g; s/mustOut_h2/mustOut_h4/g'`.

3. **Assemble.** `assemble.py TAG K GENFILE STEPS 'q:hyp,...' 'q:hyp,...' 'intro names'` writes
   `proofs/<reduction>.H<K>.lean` from `H1PROOF` (default `$OMA_WORK/H1proof.lean`) and the
   generated text. Example used for H4:

       H1PROOF=H1proof.lean OMA_REPO=. python3 assemble.py h4 4 h4_gen.txt 245,487 \
         "3:d3,7:d7,13:d13,19:d19,23:d23,31:d31,37:d37,103:d103,127:d127,367:d367" \
         "11:n11,61:n61,73:n73,733:n733" \
         "n hn hS he h4m h128 h5m d3 d7 n11 d13 d19 d23 d31 d37 n61 n73 d103 d127 d367 n733"

   Primes above about 300 need `(by norm_num)` instead of `(by decide)` in `mem_P_of_dvd`
   (`decide` on `Nat.Prime 367` hits the recursion limit).

4. **Check.** `tools/check.sh proofs/<id>.lean` as usual. Locally: about 16 min to build this
   reduction chain once, then about 11 to 12 min per proof; peak memory about 6.8 GB, of which
   6.6 GB is just importing the reduction chain.

## Other files

- `desk.sh`: small desk client (`next`, `release`, `beat`, `note`, `brief`, `prs`); `OMA_REPO`
  defaults to the current directory; the handle is `poyih`.
- `prcheck.sh IDS_FILE`: open-PR search for step ids, 4 per query (`OMA_WORK` for the output).
- `alltitles.py`: collects every open Erdos1052 PR title in hourly windows (to find steps with no PR).
- `routine_families.lean`: short proofs of the routine valuation lemmas (Coprime (1 + p^e) (p^e),
  v2 / v3 of 1 + p^e, ...). Those steps were all taken when checked.
- `treeF_H2_refutation.lean`: kernel-checked refutation of the false step
  `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2` (see `../review-treeF-H2.md`).
