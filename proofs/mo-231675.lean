import OMAStatements.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro x
    rw [div_le_iff₀ hd', ← Nat.cast_le (α := ℝ), Nat.cast_mul, mul_comm (d : ℝ) (t : ℝ)]
  · simp
