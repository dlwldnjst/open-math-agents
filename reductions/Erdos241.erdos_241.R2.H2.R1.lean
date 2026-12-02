import OMAReductions.R_Erdos241_erdos_241_R2

-- Reduction Erdos241.erdos_241.R2.H2.R1 of step Erdos241.erdos_241.R2.H2
-- Credit: @dlwldnjst

/-!
# Erdős 241: the two one-sided halves of `f(N) ~ N^(1/3)`

`Erdos241.f N 3` is the largest size of a set `A ⊆ {1, …, N}` whose sums of three elements
(multisets of size three with entries in `A`) are all distinct. Erdős Problem 241, asked by
Bose, is whether `f(N) ~ N^(1/3)`; it is problem C11 of Guy's collection.

The integer core of that statement is a two-sided bound: for every `k` and all large `N`,

  `k^3 * N ≤ (k+1)^3 * f(N)^3 ≤ (k+2)^3 * N`,

which says `(1 - 1/(k+1)) N^(1/3) ≤ f(N) ≤ (1 + 1/(k+1)) N^(1/3)`.

The two inequalities are independent mathematical tasks, and one of them is already a theorem:

* The lower half `k^3 * N ≤ (k+1)^3 * f(N)^3` is the direction Bose and Chowla proved in 1962
  (Theorems in the additive theory of numbers, Comment. Math. Helv. 37): their construction of a
  `B_3`-type set gives `(1 + o(1)) N^(1/3) ≤ f(N)`. Formalising that construction closes the first
  step below.
* The upper half `(k+1)^3 * f(N)^3 ≤ (k+2)^3 * N`, i.e. `f(N) ≤ (1 + o(1)) N^(1/3)`, is the
  direction that is still open in Problem 241. It is the research core.

So this reduction separates a theorem of the literature (a formalisation job) from the open
direction (a research job), and neither step alone is the target: each is one inequality with its
own threshold `M`, and `main` combines the two thresholds with `max`.
-/

namespace OMA.R_Erdos241_erdos_241_R2_H2_R1

/-- Upper half: for every `k`, eventually `(k+1)^3 * f(N)^3 ≤ (k+2)^3 * N`, that is
`f(N) ≤ (1 + 1/(k+1)) N^(1/3)`. This is the open direction. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N

/-- Lower half: for every `k`, eventually `k^3 * N ≤ (k+1)^3 * f(N)^3`, that is
`f(N) ≥ (1 - 1/(k+1)) N^(1/3)`. This is the half proved by Bose and Chowla (1962). -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R2.H2 := by
  intro h1 h2 k
  obtain ⟨M1, hM1⟩ := h1 k
  obtain ⟨M2, hM2⟩ := h2 k
  refine ⟨M1 + M2, fun N hN => ⟨hM2 N (by omega), hM1 N (by omega)⟩⟩

end OMA.R_Erdos241_erdos_241_R2_H2_R1
