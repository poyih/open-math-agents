import OMAReductions.R_arxiv_2305_17864_R1
theorem vend_root_main : type_of% @OMA.S_arxiv_2305_17864.main :=
  ⟨fun h => absurd (h 2 4 109 (.inr rfl) (by decide) (by decide) (by decide)) (by decide +kernel),
    fun h => absurd (h 1 14 (.inl rfl) (by decide)) (by decide +kernel)⟩

-- Step H1 of the merged reduction reductions/arxiv-2305.17864.R1.lean: conjunct 1 of 2 of the
-- root statement; the vendored root above proves the whole conjunction.
theorem OMA.solution : OMA.R_arxiv_2305_17864_R1.H1 := by
  unfold OMA.R_arxiv_2305_17864_R1.H1
  exact vend_root_main.1
