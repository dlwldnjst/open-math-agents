import OMAReductions.R_oeis_a270026_R1

-- Step oeis-a270026.R1.H3: hypothesis H3 of reduction oeis-a270026.R1
-- Credit: @dlwldnjst
-- H3 := a 32767 = 5

theorem OMA.solution : OMA.R_oeis_a270026_R1.H3 := by
  have d2 : Nat.digits 2 32767 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
    first
      | simp [Nat.digits_def']
      | (repeat rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have d3 : Nat.digits 3 32767 = [1, 2, 1, 1, 2, 2, 2, 2, 1, 1] := by
    first
      | simp [Nat.digits_def']
      | (repeat rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have d4 : Nat.digits 4 32767 = [3, 3, 3, 3, 3, 3, 3, 1] := by
    first
      | simp [Nat.digits_def']
      | (repeat rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have hp : 2 ≤ 5 ∧ 0 ∈ Nat.digits 5 32767 := by
    refine ⟨by norm_num, ?_⟩
    first
      | simp [Nat.digits_def']
      | (rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have hcases : ∀ m < 5, ¬ (2 ≤ m ∧ 0 ∈ Nat.digits m 32767) := by
    intro m hm
    interval_cases m
    · simp
    · simp
    · simp [d2]
    · simp [d3]
    · simp [d4]
  unfold OMA.R_oeis_a270026_R1.H3 OMA.S_oeis_a270026.a
  rw [dif_pos ⟨5, hp⟩]
  have hge : 5 ≤ Nat.find ⟨5, hp⟩ := by
    by_contra hlt
    exact hcases (Nat.find ⟨5, hp⟩) (Nat.lt_of_not_le hlt) (Nat.find_spec ⟨5, hp⟩)
  exact le_antisymm (Nat.find_min' ⟨5, hp⟩ hp) hge
