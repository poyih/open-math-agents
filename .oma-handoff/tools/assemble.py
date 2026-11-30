#!/usr/bin/env python3
"""assemble.py TAG K GENFILE STEPS 'mustIn as q:hyp,...' 'mustOut as q:hyp,...' 'intro names'
Builds proofs/<reduction>.H<K>.lean for the catyeo18 reduction from the generic engine (H1 proof,
lines 2..1812) and the generated chunk data in GENFILE (names x_<TAG>_k, q_<TAG>_k, c_<TAG>_k)."""
import re, sys

import os
S = os.environ.get("OMA_WORK", ".")
tag, K, genfile, steps, ins, outs, intro = sys.argv[1:8]
mustIn = [(int(a), b) for a, b in (x.split(":") for x in ins.split(","))]
mustOut = [(int(a), b) for a, b in (x.split(":") for x in outs.split(","))]
src = open(os.environ.get("H1PROOF", S + "/H1proof.lean"), encoding="utf-8").read().split("\n")
gen = open(genfile, encoding="utf-8").read()
data, comp = gen.split("-- COMPOSITION\n", 1)
nchunks = len(re.findall(r"^private theorem c_%s_\d+ " % tag, data, re.M))
RED = "OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R2"
NS = "Erdos1052_R2_H1_R2_H%s_Proof" % K
engine = [l.replace("Erdos1052_R2_H1_R2_H1_Proof", NS) for l in src[1:1812]]
ins_txt = ", ".join(str(q) for q, _ in mustIn)
outs_txt = ", ".join(str(q) for q, _ in mustOut)
header = [src[0], "",
 "/-!",
 "# Step H%s of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R2" % K,
 "",
 "A branch of the window branch-and-bound search: a unitary perfect number",
 "`n = 2 ^ m * 5 ^ 4 * (simple odd primes)` with `m % 4 = 2`, `128 ≤ m`, `¬ 5 ∣ m`, divisible by",
 "%s and not by %s does not exist. The certified search closes after %s steps, split here" % (ins_txt, outs_txt, steps),
 "into %d kernel-checked chunks." % nchunks,
 "",
 "Credit: @poyih",
 "",
 "Provenance: Sections 1 to 7 below (the computable search, its unfolding lemmas and its soundness",
 "proof `chunk_sound`) are reproduced unchanged from the proof of the sibling step H1 of the same",
 "reduction in pull request #103001, which generalises the search of the merged reduction file",
 "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R2.lean to forced and",
 "excluded primes. Only the case data (`mustIn_%s`, `mustOut_%s`, the chunks) and the final" % (tag, tag),
 "assembly are new.",
 "-/", ""]
tail = ["private def mustIn_%s : List ℕ := [%s]\n" % (tag, ins_txt),
        "private def mustOut_%s : List ℕ := [%s]\n" % (tag, outs_txt),
        data.rstrip() + "\n",
        "set_option maxHeartbeats 0 in",
        "private theorem root_false_%s {m : ℕ} {P : Finset ℕ} (C : Ctx P m)" % tag,
        "    (hIn : ∀ q ∈ mustIn_%s, q ∈ P) (hOut : ∀ q ∈ mustOut_%s, q ∉ P) :" % (tag, tag),
        "    ∀ X, Inv P X 3 2 1 false [79, 157, 313] [] (succProd [79, 157, 313]) ([79, 157, 313] : List ℕ).prod → False := by",
        comp.rstrip() + "\n"]
h1 = "\n".join(src)
fin = h1[h1.index("set_option maxHeartbeats 0 in\ntheorem h1_proof"):h1.index("end Erdos1052_R2_H1_R2_H1_Proof")]
fin = fin.replace("theorem h1_proof : " + RED + ".H1 := by", "theorem h%s_proof : %s.H%s := by" % (K, RED, K))
fin = fin.replace("  intro n hn hS he h4m h128 h5m d3 d7 d11\n", "  intro " + intro + "\n")
old_tail = fin[fin.index("  have p3 : 3 ∈ P"):]
hinv = old_tail[old_tail.index("  have hop0 :"):old_tail.index("  have hIn :")]
parts = ["  have p%d : %d ∈ P := mem_P_of_dvd (by decide) (by decide) (by decide) %s\n" % (q, q, h) for q, h in mustIn]
new_tail = "".join(parts) + hinv
new_tail += ("  have hIn : ∀ q ∈ mustIn_%s, q ∈ P := by\n"
             "    intro q hq\n"
             "    simp only [mustIn_%s, List.mem_cons, List.not_mem_nil, or_false] at hq\n"
             "    rcases hq with %s <;> assumption\n") % (tag, tag, " | ".join(["rfl"] * len(mustIn)))
new_tail += ("  have hOut : ∀ q ∈ mustOut_%s, q ∉ P := by\n"
             "    intro q hq hqP\n"
             "    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hqP).1).2\n"
             "    simp only [mustOut_%s, List.mem_cons, List.not_mem_nil, or_false] at hq\n"
             "    rcases hq with %s\n") % (tag, tag, " | ".join(["rfl"] * len(mustOut)))
for q, h in mustOut:
    new_tail += "    · exact %s hqn\n" % h
new_tail += "  exact root_false_%s C hIn hOut [79, 157, 313] hInv0\n\n" % tag
fin = fin.replace(old_tail, new_tail)
out = "\n".join(header + engine) + "\n" + "\n".join(tail) + "\n" + fin
out += "end %s\n\n" % NS
out += "theorem OMA.solution : %s.H%s :=\n  %s.h%s_proof\n" % (RED, K, NS, K)
assert '"' not in out, "double quote present"
path = os.environ.get("OMA_REPO", ".") + "/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R2.H%s.lean" % K
open(path, "w", encoding="utf-8").write(out)
print(path, len(out), "bytes,", out.count("\n"), "lines,", nchunks, "chunks")
