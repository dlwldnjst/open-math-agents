import OMAStatements.S_mo_27738

open OMA.S_mo_27738

theorem OMA.solution : type_of% @OMA.S_mo_27738.main := by
  intro n x₀ x
  rw [solve]
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨fun i => ?_, h⟩
    have hsum : (x i) ^ 2 ≤ ∑ j, (x j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hsq : (x i) ^ 2 < x₀ ^ 2 := by nlinarith [hsum, h]
    have hcast : ((x₀.natAbs : ℤ)) ^ 2 = x₀ ^ 2 := by rw [Int.natAbs_sq]
    have hlo : -((x₀.natAbs : ℤ)) ≤ x i := by
      by_contra hc
      push_neg at hc
      nlinarith [hsq, hcast, sq_nonneg (x i + (x₀.natAbs : ℤ))]
    have hhi : x i ≤ (x₀.natAbs : ℤ) := by
      by_contra hc
      push_neg at hc
      nlinarith [hsq, hcast, sq_nonneg (x i - (x₀.natAbs : ℤ))]
    have hnn : (0 : ℤ) ≤ x i + (x₀.natAbs : ℤ) := by linarith
    refine ⟨(x i + (x₀.natAbs : ℤ)).toNat, ?_, ?_⟩
    · have hcast' : ((x i + (x₀.natAbs : ℤ)).toNat : ℤ) = x i + (x₀.natAbs : ℤ) :=
        Int.toNat_of_nonneg hnn
      have hb : (x i + (x₀.natAbs : ℤ)).toNat ≤ 2 * x₀.natAbs := by omega
      omega
    · have hcast' : ((x i + (x₀.natAbs : ℤ)).toNat : ℤ) = x i + (x₀.natAbs : ℤ) :=
        Int.toNat_of_nonneg hnn
      omega
