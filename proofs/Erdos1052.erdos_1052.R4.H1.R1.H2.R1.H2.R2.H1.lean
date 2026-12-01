import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Few prime factors of `m` can exceed the `k`-th root of `m`

Proves `H1` of `Erdos1052.erdos_1052.R4.H1.R1.H2.R1.H2.R2`: for `m > 0` and `k > 0`, the number of
prime factors `p` of `m` with `m < p ^ k` is less than `k`.

Let `A` be that set of primes and put `P = ∏ p ∈ A, p`. Every `p ∈ A` divides `m`, so `P` divides `m`
and therefore `P ^ k ≤ m ^ k`. On the other hand every `p ∈ A` has `p ^ k > m`, so for `m > 1` the
product `∏ p ∈ A, p ^ k = P ^ k` is strictly larger than `m ^ #A`, since it is a nonempty product of
factors strictly larger than `m`. Hence `m ^ #A < m ^ k`, which forces `#A < k`. For `m = 1` there is
no prime factor at all, so the claim is vacuous.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2.H1 := by
  intro m k hm hk
  rcases eq_or_lt_of_le (show 1 ≤ m from hm) with hm1 | hm2
  · rw [← hm1]
    simpa using hk
  · set A := m.primeFactors.filter (fun p => m < p ^ k) with hAdef
    have hmem : ∀ p, p ∈ A ↔ p ∈ m.primeFactors ∧ m < p ^ k := by
      intro p
      rw [hAdef]
      exact Finset.mem_filter
    have hlt : ∀ p ∈ A, m < p ^ k := fun p hp => ((hmem p).mp hp).2
    have hsub : A ⊆ m.primeFactors := fun p hp => ((hmem p).mp hp).1
    by_contra hcon
    simp only [not_lt] at hcon
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hstrict : m ^ A.card < ∏ p ∈ A, p ^ k :=
      calc m ^ A.card = ∏ _p ∈ A, m := (Finset.prod_const m).symm
        _ < ∏ p ∈ A, p ^ k :=
          Finset.prod_lt_prod_of_nonempty (fun _ _ => hm) (fun p hp => hlt p hp) hAne
    have hdv : (∏ p ∈ A, p) ∣ m :=
      (Finset.prod_dvd_prod_of_subset A m.primeFactors (fun p => p) hsub).trans
        (Nat.prod_primeFactors_dvd m)
    have hle2 : (∏ p ∈ A, p) ^ k ≤ m ^ k :=
      Nat.le_of_dvd (Nat.pow_pos hm k) (pow_dvd_pow_of_dvd hdv k)
    have hrew : ∏ p ∈ A, p ^ k = (∏ p ∈ A, p) ^ k := Finset.prod_pow A k (fun p => p)
    rw [hrew] at hstrict
    have hlt2 : m ^ A.card < m ^ k := lt_of_lt_of_le hstrict hle2
    have hcard : A.card < k := (Nat.pow_lt_pow_iff_right hm2).mp hlt2
    omega
