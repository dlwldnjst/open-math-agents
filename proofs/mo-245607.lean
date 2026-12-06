-- mo-245607: at level n exactly the polynomials of natDegree at most 2^n occur
import OMAStatements.S_mo_245607

open Polynomial
open OMA.S_mo_245607

lemma aux_fwd_zero : ∀ w : Weights 0, ∃ p : Polynomial ℝ,
    p.natDegree ≤ 2 ^ 0 ∧ ∀ x : ℝ, output w x = p.eval x := by
  intro w
  cases w with
  | base a b =>
    refine ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, ?_, ?_⟩
    · have h1 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_C_mul_X_pow_le a 1
      have h2 : (Polynomial.C b).natDegree ≤ 0 := le_of_eq (Polynomial.natDegree_C b)
      have h3 := Polynomial.natDegree_add_le_of_le h1 h2
      simpa using h3
    · intro x
      show a * x + b = (Polynomial.C a * Polynomial.X + Polynomial.C b).eval x
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

lemma aux_fwd_succ (n : ℕ)
    (ih : ∀ w : Weights n, ∃ p : Polynomial ℝ,
      p.natDegree ≤ 2 ^ n ∧ ∀ x : ℝ, output w x = p.eval x)
    (ww : Weights (n + 1)) : ∃ p : Polynomial ℝ,
    p.natDegree ≤ 2 ^ (n + 1) ∧ ∀ x : ℝ, output ww x = p.eval x := by
  cases ww with
  | layer sub wv b c d =>
    choose pf hph using ih
    let p : Fin 3 → Polynomial ℝ := fun j => pf (sub j)
    have hpdeg : ∀ j : Fin 3, (p j).natDegree ≤ 2 ^ n := fun j => (hph (sub j)).1
    have hpval : ∀ (j : Fin 3) (x : ℝ), output (sub j) x = (p j).eval x := fun j => (hph (sub j)).2
    refine ⟨Polynomial.C d + ∑ i : Fin 4,
      Polynomial.C (c i) * (Polynomial.C (b i) + ∑ j : Fin 3, Polynomial.C (wv i j) * p j) ^ 2, ?_, ?_⟩
    · have hinner : ∀ i : Fin 4,
          (Polynomial.C (b i) + ∑ j : Fin 3, Polynomial.C (wv i j) * p j).natDegree ≤ 2 ^ n := by
        intro i
        have hs : (∑ j : Fin 3, Polynomial.C (wv i j) * p j).natDegree ≤ 2 ^ n := by
          refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ ?_
          intro j _
          exact (Polynomial.natDegree_C_mul_le (wv i j) (p j)).trans (hpdeg j)
        refine (Polynomial.natDegree_add_le_of_le (le_of_eq (Polynomial.natDegree_C (b i))) hs).trans ?_
        simp
      have hsum : (∑ i : Fin 4, Polynomial.C (c i) *
          (Polynomial.C (b i) + ∑ j : Fin 3, Polynomial.C (wv i j) * p j) ^ 2).natDegree ≤ 2 ^ (n + 1) := by
        refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ ?_
        intro i _
        refine (Polynomial.natDegree_C_mul_le (c i) _).trans ?_
        refine (Polynomial.natDegree_pow_le_of_le 2 (hinner i)).trans ?_
        rw [pow_succ']
      refine (Polynomial.natDegree_add_le_of_le (le_of_eq (Polynomial.natDegree_C d)) hsum).trans ?_
      simp
    · intro x
      have hL : output (Weights.layer sub wv b c d) x
          = d + ∑ i : Fin 4, c i * (b i + ∑ j : Fin 3, wv i j * (p j).eval x) ^ 2 := by
        show d + ∑ i : Fin 4, c i * (b i + ∑ j : Fin 3, wv i j * output (sub j) x) ^ 2
          = d + ∑ i : Fin 4, c i * (b i + ∑ j : Fin 3, wv i j * (p j).eval x) ^ 2
        simp only [hpval]
      have hR : (Polynomial.C d + ∑ i : Fin 4,
          Polynomial.C (c i) * (Polynomial.C (b i) + ∑ j : Fin 3, Polynomial.C (wv i j) * p j) ^ 2).eval x
          = d + ∑ i : Fin 4, c i * (b i + ∑ j : Fin 3, wv i j * (p j).eval x) ^ 2 := by
        simp [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C]
      rw [hL, hR]

lemma aux_fwd (n : ℕ) : ∀ w : Weights n, ∃ p : Polynomial ℝ,
    p.natDegree ≤ 2 ^ n ∧ ∀ x : ℝ, output w x = p.eval x := by
  induction n with
  | zero => exact aux_fwd_zero
  | succ n ih => exact aux_fwd_succ n ih

lemma aux_bwd_zero : ∀ p : Polynomial ℝ, p.natDegree ≤ 2 ^ 0 → ∃ w : Weights 0, output w = p.eval := by
  intro p hp
  obtain ⟨a, b, h⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (by simpa using hp)
  refine ⟨Weights.base a b, ?_⟩
  rw [h]
  funext x
  show a * x + b = (Polynomial.C a * Polynomial.X + Polynomial.C b).eval x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

lemma aux_bwd_succ (n : ℕ)
    (ih : ∀ p : Polynomial ℝ, p.natDegree ≤ 2 ^ n → ∃ w : Weights n, output w = p.eval)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 ^ (n + 1)) :
    ∃ w : Weights (n + 1), output w = p.eval := by
  let d : ℕ := 2 ^ n
  have hd : d = 2 ^ n := rfl
  have hmonic : (Polynomial.X ^ d : Polynomial ℝ).Monic := Polynomial.monic_X_pow d
  have hdpos : 1 ≤ d := by
    rw [hd]
    exact Nat.one_le_pow' n 1
  have hXne : (Polynomial.X ^ d : Polynomial ℝ) ≠ 1 := by
    intro h1
    have h2 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
    omega
  have hsplit : p %ₘ Polynomial.X ^ d + Polynomial.X ^ d * (p /ₘ Polynomial.X ^ d) = p :=
    Polynomial.modByMonic_add_div p _
  have hq1 : (p /ₘ Polynomial.X ^ d).natDegree ≤ d := by
    rw [Polynomial.natDegree_divByMonic p hmonic, Polynomial.natDegree_X_pow]
    have hp2 : p.natDegree ≤ 2 * d := by
      rw [show 2 * d = 2 ^ (n + 1) from by rw [hd, pow_succ']]
      exact hp
    omega
  have hq3 : (p %ₘ Polynomial.X ^ d).natDegree ≤ d := by
    have hlt := (Polynomial.natDegree_modByMonic_lt p hmonic hXne).le
    rwa [Polynomial.natDegree_X_pow] at hlt
  obtain ⟨sub1, hs1⟩ := ih (p /ₘ Polynomial.X ^ d) hq1
  obtain ⟨sub2, hs2⟩ := ih (Polynomial.X ^ d) (by rw [Polynomial.natDegree_X_pow, hd])
  obtain ⟨sub3, hs3⟩ := ih (p %ₘ Polynomial.X ^ d) hq3
  let S : Fin 3 → Weights n := ![sub1, sub2, sub3]
  let W : Fin 4 → Fin 3 → ℝ := ![![1 / 2, 1 / 2, 0], ![1 / 2, -1 / 2, 0], ![0, 0, 1], ![0, 0, 1]]
  let B : Fin 4 → ℝ := ![0, 0, 1 / 2, 0]
  let Cc : Fin 4 → ℝ := ![1, -1, 1, -1]
  let Q : Fin 3 → Polynomial ℝ := ![p /ₘ Polynomial.X ^ d, Polynomial.X ^ d, p %ₘ Polynomial.X ^ d]
  refine ⟨Weights.layer S W B Cc (-1 / 4), ?_⟩
  funext x
  have hval : output (Weights.layer S W B Cc (-1 / 4)) x
      = -1 / 4 + ∑ i : Fin 4, Cc i * (B i + ∑ j : Fin 3, W i j * output (S j) x) ^ 2 := rfl
  have hsub : ∀ j : Fin 3, output (S j) x = (Q j).eval x := by
    intro j
    fin_cases j
    · simpa [S, Q] using congrFun hs1 x
    · simpa [S, Q] using congrFun hs2 x
    · simpa [S, Q] using congrFun hs3 x
  have hQ1 : (Q 1).eval x = x ^ d := by
    simp [Q]
  have hpv : p.eval x = (Q 2).eval x + x ^ d * (Q 0).eval x := by
    conv_lhs => rw [← hsplit]
    simp [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hC0 : Cc 0 = 1 := rfl
  have hC1 : Cc 1 = -1 := rfl
  have hC2 : Cc 2 = 1 := rfl
  have hC3 : Cc 3 = -1 := rfl
  have hB0 : B 0 = 0 := rfl
  have hB1 : B 1 = 0 := rfl
  have hB2 : B 2 = 1 / 2 := rfl
  have hB3 : B 3 = 0 := rfl
  have hW00 : W 0 0 = 1 / 2 := rfl
  have hW01 : W 0 1 = 1 / 2 := rfl
  have hW02 : W 0 2 = 0 := rfl
  have hW10 : W 1 0 = 1 / 2 := rfl
  have hW11 : W 1 1 = -1 / 2 := rfl
  have hW12 : W 1 2 = 0 := rfl
  have hW20 : W 2 0 = 0 := rfl
  have hW21 : W 2 1 = 0 := rfl
  have hW22 : W 2 2 = 1 := rfl
  have hW30 : W 3 0 = 0 := rfl
  have hW31 : W 3 1 = 0 := rfl
  have hW32 : W 3 2 = 1 := rfl
  rw [hval, hpv]
  simp only [hsub, Fin.sum_univ_four, Fin.sum_univ_three, hQ1,
    hC0, hC1, hC2, hC3, hB0, hB1, hB2, hB3,
    hW00, hW01, hW02, hW10, hW11, hW12, hW20, hW21, hW22, hW30, hW31, hW32]
  ring

lemma aux_bwd (n : ℕ) : ∀ p : Polynomial ℝ,
    p.natDegree ≤ 2 ^ n → ∃ w : Weights n, output w = p.eval := by
  induction n with
  | zero => exact aux_bwd_zero
  | succ n ih => exact aux_bwd_succ n ih

theorem OMA.solution : type_of% @OMA.S_mo_245607.main := by
  intro n f
  constructor
  · rintro ⟨w, rfl⟩
    exact aux_fwd n w
  · rintro ⟨p, hp, hf⟩
    obtain ⟨w, hw⟩ := aux_bwd n p hp
    exact ⟨w, by funext x; rw [hw, hf x]⟩
