import OMAReductions.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2_H1_R1
import Mathlib

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2_H1_R1.H2
  intro h
  filter_upwards [h] with n hn hev
  rw [hn hev]
  omega
