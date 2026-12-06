import OMAReductions.R_oeis_a160487_R1

-- Step oeis-a160487.R1.H3: hypothesis H3 of reduction oeis-a160487.R1
-- Credit: @dlwldnjst
-- H3 := a 7 = 210

theorem OMA.solution : OMA.R_oeis_a160487_R1.H3 := by
  unfold OMA.R_oeis_a160487_R1.H3
  first | rfl | decide
