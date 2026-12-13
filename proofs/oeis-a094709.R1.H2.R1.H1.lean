import OMAReductions.R_oeis_a094709_R1_H2_R1

-- Step H1 of oeis-a094709.R1.H2.R1: the reduction file proves this statement in-file as the public
-- theorem `H1_holds` (explicit primorial-band witnesses for n = 4, 5, 6); reuse it.
theorem OMA.solution : OMA.R_oeis_a094709_R1_H2_R1.H1 :=
  OMA.R_oeis_a094709_R1_H2_R1.H1_holds
