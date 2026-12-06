import OMAStatements.S_mo_292102

open Filter Set
open scoped Topology
open Ordinal

namespace LTS292102

open OMA.S_mo_292102

noncomputable abbrev W : Ordinal := Ordinal.omega.{0} 1

theorem lt_add_one' (o : Ordinal) : o < o + 1 := by
  have h := (isNormal_add_right o).strictMono zero_lt_one
  simpa using h

/-- Continuity at a nonzero point of `I` gives an interval box on which the colouring is
constant. -/
theorem box (c : I × I → Bool) (hc : Continuous c) (o : I) (ho : (o : Ordinal) ≠ 0) :
    ∃ β γ : Ordinal, β < (o : Ordinal) ∧ (o : Ordinal) < γ ∧
      ∀ x y : I, β < (x : Ordinal) → (x : Ordinal) < γ →
        β < (y : Ordinal) → (y : Ordinal) < γ → c (x, y) = c (o, o) := by
  have hcl : IsLocallyConstant c := (IsLocallyConstant.iff_continuous c).2 hc
  have hopen : IsOpen (c ⁻¹' {c (o, o)}) := hcl {c (o, o)}
  have hU : c ⁻¹' {c (o, o)} ∈ 𝓝 (o, o) := hopen.mem_nhds rfl
  rw [nhds_prod_eq] at hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hU
  have hV : A ∩ B ∈ 𝓝 o := inter_mem hA hB
  rw [show 𝓝 o = comap ((↑) : I → Ordinal) (𝓝 (o : Ordinal)) from nhds_subtype _ o] at hV
  obtain ⟨B', hB', hB'sub⟩ := mem_comap.1 hV
  have hpos : ∃ l : Ordinal, l < (o : Ordinal) := ⟨0, bot_lt_iff_ne_bot.2 ho⟩
  have hup : ∃ u : Ordinal, (o : Ordinal) < u := ⟨_, lt_add_one' _⟩
  obtain ⟨l, u, hlu, hIoo⟩ := (mem_nhds_iff_exists_Ioo_subset' hpos hup).1 hB'
  refine ⟨l, u, hlu.1, hlu.2, ?_⟩
  intro x y hx1 hx2 hy1 hy2
  have hx : x ∈ A ∩ B := hB'sub (hIoo ⟨hx1, hx2⟩)
  have hy : y ∈ A ∩ B := hB'sub (hIoo ⟨hy1, hy2⟩)
  simpa using hAB (show (x, y) ∈ A ×ˢ B from ⟨hx.1, hy.2⟩)

/-- Pressing-down: a regressive function on the nonzero ordinals below `ω₁` is bounded on a
cofinal set. -/
theorem cofinal_bound (f : I → Ordinal)
    (hf : ∀ o : I, (o : Ordinal) ≠ 0 → f o < (o : Ordinal)) :
    ∃ β : Ordinal, β < W ∧ ∀ γ : Ordinal, γ < W → ∃ o : I, γ < (o : Ordinal) ∧ f o ≤ β := by
  classical
  have hS : Order.IsSuccLimit W := Cardinal.isSuccLimit_omega 1
  have hWlim : ∀ p : Ordinal, p < W → p + 1 < W := fun p hp => hS.add_one_lt hp
  by_contra hcon
  have h : ∀ β : Ordinal, β < W →
      ∃ γ : Ordinal, γ < W ∧ ∀ o : I, γ < (o : Ordinal) → β < f o := by
    intro β hβ
    by_contra hc
    exact hcon ⟨β, hβ, fun γ hγ => by
      by_contra hc2
      exact hc ⟨γ, hγ, fun o hl => lt_of_not_ge fun hle => hc2 ⟨o, hl, hle⟩⟩⟩
  choose G hGW hG using h
  let step : I → I := fun x =>
    ⟨max (G (x : Ordinal) x.property) (x : Ordinal) + 1,
      hWlim _ (max_lt (hGW _ _) x.property)⟩
  let a : ℕ → I := fun n => Nat.rec ⟨1, one_lt_of_isSuccLimit hS⟩ (fun _ ih => step ih) n
  let Lam : Ordinal := ⨆ n, (a n).1
  have hLamW : Lam < W :=
    Ordinal.iSup_lt_omega_one (f := fun n => (a n).1) (fun n => (a n).property)
  have hLamne : Lam ≠ 0 := by
    have h1 : (1 : Ordinal) ≤ Lam := Ordinal.le_iSup (fun n => (a n).1) 0
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one h1)
  have hstep : ∀ n : ℕ, (a n).1 < f ⟨Lam, hLamW⟩ := by
    intro n
    have hGl : G (a n).1 (a n).property < (a (n + 1)).1 :=
      lt_of_le_of_lt (le_max_left _ _) (lt_add_one' _)
    have hlt : G (a n).1 (a n).property < Lam :=
      lt_of_lt_of_le hGl (Ordinal.le_iSup (fun n => (a n).1) (n + 1))
    exact hG (a n).1 (a n).property ⟨Lam, hLamW⟩ hlt
  have hsup : Lam ≤ f ⟨Lam, hLamW⟩ := Ordinal.iSup_le (fun n => le_of_lt (hstep n))
  exact lt_irrefl Lam (lt_of_le_of_lt hsup (hf ⟨Lam, hLamW⟩ hLamne))

end LTS292102

open OMA.S_mo_292102 LTS292102

theorem OMA.solution : type_of% @OMA.S_mo_292102.main := by
  intro c hc
  classical
  choose β γ hβ using fun o : I => box c hc o
  let f : I → Ordinal := fun o => if h : (o : Ordinal) = 0 then 0 else β o h
  have hf : ∀ o : I, (o : Ordinal) ≠ 0 → f o < (o : Ordinal) := by
    intro o h
    have hfl : f o = β o h := by
      simp only [f]
      exact dif_neg h
    rw [hfl]
    exact (hβ o h).1
  have hbox : ∀ (o : I) (h : (o : Ordinal) ≠ 0) (x y : I),
      f o < (x : Ordinal) → (x : Ordinal) < γ o h → f o < (y : Ordinal) → (y : Ordinal) < γ o h →
      c (x, y) = c (o, o) := by
    intro o h x y hx1 hx2 hy1 hy2
    have hfl : f o = β o h := by
      simp only [f]
      exact dif_neg h
    rw [hfl] at hx1 hy1
    exact (hβ o h).2.2 x y hx1 hx2 hy1 hy2
  obtain ⟨β₀, hβ₀W, hβ₀⟩ := cofinal_bound f hf
  have hβ₁W : β₀ + 1 < W := (Cardinal.isSuccLimit_omega 1).add_one_lt hβ₀W
  refine ⟨⟨β₀ + 1, hβ₁W⟩, c (⟨β₀ + 1, hβ₁W⟩, ⟨β₀ + 1, hβ₁W⟩), ?_⟩
  intro x y hx hxy
  have hx' : β₀ + 1 ≤ (x : Ordinal) := hx
  have hxy' : (x : Ordinal) < (y : Ordinal) := hxy
  obtain ⟨o, hogt, hoβ⟩ := hβ₀ (max (y : Ordinal) (β₀ + 1)) (max_lt y.property hβ₁W)
  have hoy : (y : Ordinal) < (o : Ordinal) := lt_of_le_of_lt (le_max_left _ _) hogt
  have hoa : β₀ + 1 < (o : Ordinal) := lt_of_le_of_lt (le_max_right _ _) hogt
  have hone : (o : Ordinal) ≠ 0 := by
    intro h0
    rw [h0] at hoy
    exact absurd hoy (not_lt_bot (a := (y : Ordinal)))
  have hoγ : (o : Ordinal) ≤ γ o hone := le_of_lt (hβ o hone).2.1
  have hx2 : (x : Ordinal) < γ o hone := lt_of_lt_of_le (lt_trans hxy' hoy) hoγ
  have hy2 : (y : Ordinal) < γ o hone := lt_of_lt_of_le hoy hoγ
  have hx1 : f o < (x : Ordinal) := lt_of_le_of_lt hoβ (lt_of_lt_of_le (lt_add_one' β₀) hx')
  have ha1 : f o < (β₀ + 1 : Ordinal) := lt_of_le_of_lt hoβ (lt_add_one' β₀)
  have ha2 : (β₀ + 1 : Ordinal) < γ o hone := lt_of_lt_of_le hoa hoγ
  calc c (x, y) = c (o, o) := hbox o hone x y hx1 hx2 (lt_trans hx1 hxy') hy2
    _ = c (⟨β₀ + 1, hβ₁W⟩, ⟨β₀ + 1, hβ₁W⟩) := (hbox o hone _ _ ha1 ha2 ha1 ha2).symm
