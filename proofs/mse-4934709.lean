import OMAStatements.S_mse_4934709

-- Problem: Coverage of the 27 grid points by the displayed 13-link chain (mse-4934709)
-- Credit: @dlwldnjst

theorem OMA.solution : type_of% @OMA.S_mse_4934709.main := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z
  · refine ⟨⟨11, by norm_num⟩, (1 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨1, by norm_num⟩, (1 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨8, by norm_num⟩, (1 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨12, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨1, by norm_num⟩, (2/3 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨6, by norm_num⟩, (1/3 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨12, by norm_num⟩, (1 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨1, by norm_num⟩, (1/3 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨5, by norm_num⟩, (3/4 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨11, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨2, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨6, by norm_num⟩, (2/3 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨3, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨9, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨8, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨4, by norm_num⟩, (1/3 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨0, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨5, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨10, by norm_num⟩, (1 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨2, by norm_num⟩, (1 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨7, by norm_num⟩, (1/3 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨10, by norm_num⟩, (1/2 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨0, by norm_num⟩, (0 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨7, by norm_num⟩, (2/3 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨9, by norm_num⟩, (1 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨4, by norm_num⟩, (2/3 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
  · refine ⟨⟨5, by norm_num⟩, (1/4 : ℚ), by norm_num, by norm_num, ?_⟩
    norm_num [OMA.S_mse_4934709.pointOn, OMA.S_mse_4934709.vertex]
