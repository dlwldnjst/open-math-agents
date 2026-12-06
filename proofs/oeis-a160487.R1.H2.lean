import OMAReductions.R_oeis_a160487_R1

-- Step oeis-a160487.R1.H2: hypothesis H2 of reduction oeis-a160487.R1
-- Credit: @dlwldnjst
-- H2 := a 6 = -7497

theorem OMA.solution : OMA.R_oeis_a160487_R1.H2 := by
  unfold OMA.R_oeis_a160487_R1.H2
  first | rfl | decide
