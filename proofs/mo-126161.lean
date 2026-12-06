import OMAStatements.S_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨(Finset.Icc 1 m).product (Finset.Icc 1 n), ?_, ?_⟩
  · rw [Finset.card_product]
    simp
  · intro z hz
    rw [Finset.mem_product] at hz
    obtain ⟨h1, h2⟩ := hz
    rw [Finset.mem_Icc] at h1 h2
    refine ⟨h1.1, h2.1, ?_⟩
    have hkey : (2 * n + 1) * m + (2 * m + 1) * n + (m + n + 1) = (2 * m + 1) * (2 * n + 1) := by
      ring
    have hb1 : (2 * n + 1) * z.1 ≤ (2 * n + 1) * m := Nat.mul_le_mul_left _ h1.2
    have hb2 : (2 * m + 1) * z.2 ≤ (2 * m + 1) * n := Nat.mul_le_mul_left _ h2.2
    have hsum : (2 * n + 1) * z.1 + (2 * m + 1) * z.2 ≤ (2 * n + 1) * m + (2 * m + 1) * n :=
      Nat.add_le_add hb1 hb2
    calc (2 * n + 1) * z.1 + (2 * m + 1) * z.2 ≤ (2 * n + 1) * m + (2 * m + 1) * n := hsum
      _ < (2 * n + 1) * m + (2 * m + 1) * n + (m + n + 1) := by omega
      _ = (2 * m + 1) * (2 * n + 1) := hkey
