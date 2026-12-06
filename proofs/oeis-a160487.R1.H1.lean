import OMAReductions.R_oeis_a160487_R1

-- Step oeis-a160487.R1.H1: hypothesis H1 of reduction oeis-a160487.R1
-- Credit: @dlwldnjst
-- H1 := a 5 = 59845

theorem OMA.solution : OMA.R_oeis_a160487_R1.H1 := by
  unfold OMA.R_oeis_a160487_R1.H1
  first | rfl | decide
