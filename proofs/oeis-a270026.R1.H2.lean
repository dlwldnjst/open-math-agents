import OMAReductions.R_oeis_a270026_R1

-- Step oeis-a270026.R1.H2: hypothesis H2 of reduction oeis-a270026.R1
-- Credit: @dlwldnjst
-- H2 := a 7 = 7

theorem OMA.solution : OMA.R_oeis_a270026_R1.H2 := by
  have d2 : Nat.digits 2 7 = [1, 1, 1] := by
    first
      | simp [Nat.digits_def']
      | (repeat rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have d3 : Nat.digits 3 7 = [1, 2] := by
    first
      | simp [Nat.digits_def']
      | (repeat rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have d4 : Nat.digits 4 7 = [3, 1] := by
    first
      | simp [Nat.digits_def']
      | (repeat rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have d5 : Nat.digits 5 7 = [2, 1] := by
    first
      | simp [Nat.digits_def']
      | (repeat rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have d6 : Nat.digits 6 7 = [1, 1] := by
    first
      | simp [Nat.digits_def']
      | (repeat rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have hp : 2 ≤ 7 ∧ 0 ∈ Nat.digits 7 7 := by
    refine ⟨by norm_num, ?_⟩
    first
      | simp [Nat.digits_def']
      | (rw [Nat.digits_def' (by norm_num) (by norm_num)]; simp)
      | decide
  have hcases : ∀ m < 7, ¬ (2 ≤ m ∧ 0 ∈ Nat.digits m 7) := by
    intro m hm
    interval_cases m
    · simp
    · simp
    · simp [d2]
    · simp [d3]
    · simp [d4]
    · simp [d5]
    · simp [d6]
  unfold OMA.R_oeis_a270026_R1.H2 OMA.S_oeis_a270026.a
  rw [dif_pos ⟨7, hp⟩]
  have hge : 7 ≤ Nat.find ⟨7, hp⟩ := by
    by_contra hlt
    exact hcases (Nat.find ⟨7, hp⟩) (Nat.lt_of_not_le hlt) (Nat.find_spec ⟨7, hp⟩)
  exact le_antisymm (Nat.find_min' ⟨7, hp⟩ hp) hge
