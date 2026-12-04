import OMAReductions.R_oeis_a248593_R1_H2_R1_H2_R1

-- Step oeis-a248593.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a248593.R1.H2.R1.H2.R1
-- Credit: @dlwldnjst
--
-- The merged reduction proves this statement itself as the lemma `covered`: the checked
-- initial range up to 2520 together with the 41-smooth offsets analysed in that file.

theorem OMA.solution : OMA.R_oeis_a248593_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a248593_R1_H2_R1_H2_R1.covered
