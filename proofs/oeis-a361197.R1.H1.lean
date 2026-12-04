import OMAReductions.R_oeis_a361197_R1

-- Step oeis-a361197.R1.H1: hypothesis H1 of reduction oeis-a361197.R1
-- Credit: @dlwldnjst
--
-- The merged reduction proves this statement itself as the lemma `all_finite_sieves`,
-- which rests on the finite-congruence-sieve construction `finite_cutoffs` in the same file.

theorem OMA.solution : OMA.R_oeis_a361197_R1.H1 :=
  OMA.R_oeis_a361197_R1.all_finite_sieves
