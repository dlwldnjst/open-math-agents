import OMAStatements.S_mo_232876

namespace LTS232876

open OMA.S_mo_232876

theorem p2 : ∀ m : ℕ, 0 < 2 ^ m := by
  intro m
  induction m with
  | zero => norm_num
  | succ k ih => exact Nat.mul_pos ih (by norm_num)

/-- The zeroth column of a Laver table (successor, cyclic at the top). -/
def sc {m : ℕ} (x : A m) : A m := ⟨(x.val + 1) % 2 ^ m, Nat.mod_lt _ (p2 m)⟩

/-- The top element of the Laver table `A m`. -/
def tp (m : ℕ) : A m := ⟨2 ^ m - 1, by have h := p2 m; omega⟩

theorem laver_ax {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) :
    (∀ x, (f x 0).val = (x.val + 1) % 2 ^ m) ∧
      (∀ x y z, f x (f y z) = f (f x y) (f x z)) := hf

theorem f_zero {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) (x : A m) : f x 0 = sc x :=
  Fin.ext ((laver_ax hf).1 x)

/-- The recursion `f x (y+1) = f (f x y) (x+1)` for Laver tables. -/
theorem f_step {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) (x y : A m) :
    f x (sc y) = f (f x y) (sc x) := by
  have h := (laver_ax hf).2 x y 0
  rw [f_zero hf y, f_zero hf x] at h
  exact h

theorem sc_top {m : ℕ} : sc (tp m) = 0 := by
  apply Fin.ext
  show (2 ^ m - 1 + 1) % 2 ^ m = 0
  have h1 : 2 ^ m - 1 + 1 = 2 ^ m := by have h := p2 m; omega
  rw [h1, Nat.mod_self]

/-- The row of the top element is the identity. -/
theorem tp_row_aux {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) :
    ∀ (k : ℕ) (hk : k < 2 ^ m), f (tp m) ⟨k, hk⟩ = ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
      intro hk
      show f (tp m) (0 : A m) = 0
      rw [f_zero hf, sc_top]
  | succ k ih =>
      intro hk
      have hk' : k < 2 ^ m := by omega
      have hstep : (⟨k + 1, hk⟩ : A m) = sc ⟨k, hk'⟩ := by
        apply Fin.ext
        show k + 1 = (k + 1) % 2 ^ m
        exact (Nat.mod_eq_of_lt hk).symm
      rw [hstep, f_step hf, ih hk', sc_top, f_zero hf]

theorem tp_row {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) (y : A m) : f (tp m) y = y := by
  obtain ⟨k, hk⟩ := y
  exact tp_row_aux hf k hk

/-- For a non-top `a`, the product `f a b` is strictly larger than `a`. -/
theorem mono_aux {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) (d : ℕ) :
    ∀ (a : A m), 2 ^ m - 1 - a.val = d → a.val + 1 < 2 ^ m → ∀ b, a.val < (f a b).val := by
  refine Nat.strong_induction_on
    (p := fun e => ∀ (a : A m), 2 ^ m - 1 - a.val = e → a.val + 1 < 2 ^ m →
      ∀ b, a.val < (f a b).val) d ?_
  intro e ih e' hd ha b
  have key : ∀ (k : ℕ) (hk : k < 2 ^ m), e'.val < (f e' ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero =>
        intro hk
        show e'.val < (f e' (0 : A m)).val
        rw [f_zero hf]
        rw [show (sc e').val = e'.val + 1 from Nat.mod_eq_of_lt ha]
        omega
    | succ k ihk =>
        intro hk
        have hk' : k < 2 ^ m := by omega
        have hstep : (⟨k + 1, hk⟩ : A m) = sc ⟨k, hk'⟩ := by
          apply Fin.ext
          show k + 1 = (k + 1) % 2 ^ m
          exact (Nat.mod_eq_of_lt hk).symm
        rw [hstep, f_step hf]
        have hca : e'.val < (f e' ⟨k, hk'⟩).val := ihk hk'
        by_cases hctop : (f e' ⟨k, hk'⟩).val + 1 = 2 ^ m
        · have hct : f e' ⟨k, hk'⟩ = tp m := by
            apply Fin.ext
            show (f e' ⟨k, hk'⟩).val = 2 ^ m - 1
            omega
          rw [hct, tp_row hf (sc e')]
          rw [show (sc e').val = e'.val + 1 from Nat.mod_eq_of_lt ha]
          omega
        · have hclt : (f e' ⟨k, hk'⟩).val + 1 < 2 ^ m := by
            have hlt := (f e' ⟨k, hk'⟩).isLt
            omega
          have hsmall : 2 ^ m - 1 - (f e' ⟨k, hk'⟩).val < e := by omega
          exact lt_trans hca (ih (2 ^ m - 1 - (f e' ⟨k, hk'⟩).val) hsmall (f e' ⟨k, hk'⟩) rfl hclt (sc e'))
  exact key b.val b.isLt

theorem mono {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) (a b : A m) (ha : a.val + 1 < 2 ^ m) :
    a.val < (f a b).val :=
  mono_aux hf (2 ^ m - 1 - a.val) a rfl ha b

/-- The top element is absorbing on the right. -/
theorem tp_col {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) (x : A m) : f x (tp m) = tp m := by
  have h1 : f x (tp m) = f (f x (tp m)) (f x (tp m)) := by
    have h := (laver_ax hf).2 x (tp m) (tp m)
    rw [tp_row hf (tp m)] at h
    exact h
  by_contra hne
  have hlt : (f x (tp m)).val + 1 < 2 ^ m := by
    have hB := p2 m
    have hv := (f x (tp m)).isLt
    have hne' : (f x (tp m)).val ≠ 2 ^ m - 1 := by
      intro hc
      exact hne (Fin.ext (by show (f x (tp m)).val = (tp m).val; rw [hc]; rfl))
    omega
  have hmono := mono hf (f x (tp m)) (f x (tp m)) hlt
  rw [← h1] at hmono
  exact absurd hmono (lt_irrefl _)

/-- A move cannot destroy the top element. -/
theorem move_top {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) {u v : List (A m)}
    (h : Move f u v) : tp m ∈ u → tp m ∈ v := by
  induction h with
  | head a b s =>
      intro hmem
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with h1 | h2 | h3
      · rw [← h1]
        exact Or.inr (Or.inl rfl)
      · rw [← h2]
        exact Or.inl (tp_col hf a).symm
      · exact Or.inr (Or.inr h3)
  | tail a h ih =>
      intro hmem
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (ih h2)

/-- If the final list avoids the top, every list before a move avoids it as well. -/
theorem move_notop {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) {u v : List (A m)}
    (h : Move f u v) : (∀ a ∈ v, a.val + 1 < 2 ^ m) → ∀ a ∈ u, a.val + 1 < 2 ^ m := by
  intro hno a ha
  by_contra hc
  have hge : 2 ^ m ≤ a.val + 1 := by omega
  have htop : a = tp m := by
    apply Fin.ext
    show a.val = 2 ^ m - 1
    have hv := a.isLt
    omega
  have hmem : tp m ∈ v := move_top hf h (htop ▸ ha)
  have hcon := hno (tp m) hmem
  have htp : (tp m).val = 2 ^ m - 1 := rfl
  have hB := p2 m
  omega

/-- Base `2^m` value of a list, most significant digit first. -/
def nt (m : ℕ) : List (A m) → ℕ
  | [] => 0
  | a :: s => a.val * (2 ^ m) ^ s.length + nt m s

theorem nt_cons (m : ℕ) (a : A m) (s : List (A m)) :
    nt m (a :: s) = a.val * (2 ^ m) ^ s.length + nt m s := rfl

theorem nt_nil (m : ℕ) : nt m [] = 0 := rfl

theorem nt_lt (m : ℕ) : ∀ s : List (A m), nt m s < (2 ^ m) ^ s.length := by
  intro s
  induction s with
  | nil =>
      rw [nt_nil, List.length_nil, pow_zero]
      exact Nat.zero_lt_one
  | cons a s ih =>
      rw [nt_cons, List.length_cons]
      have ha : a.val + 1 ≤ 2 ^ m := by have := a.isLt; omega
      calc a.val * (2 ^ m) ^ s.length + nt m s
          < a.val * (2 ^ m) ^ s.length + (2 ^ m) ^ s.length := Nat.add_lt_add_left ih _
        _ = (a.val + 1) * (2 ^ m) ^ s.length := by rw [Nat.succ_mul]
        _ ≤ (2 ^ m) * (2 ^ m) ^ s.length := Nat.mul_le_mul ha (le_refl _)
        _ = (2 ^ m) ^ (s.length + 1) := by rw [pow_succ, Nat.mul_comm]

theorem move_len {m : ℕ} {f : A m → A m → A m} :
    ∀ {u v : List (A m)}, Move f u v → u.length = v.length := by
  intro u v h
  induction h with
  | head a b s => rfl
  | tail a h ih => simp [List.length_cons, ih]

/-- A move strictly increases the base-`2^m` value when the top does not occur. -/
theorem move_num {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) :
    ∀ {u v : List (A m)}, Move f u v → (∀ a ∈ u, a.val + 1 < 2 ^ m) → nt m u < nt m v := by
  intro u v h
  induction h with
  | head a b s =>
      intro hno
      have ha : a.val + 1 < 2 ^ m := hno a (by simp)
      have hmono : a.val < (f a b).val := mono hf a b ha
      have hb : nt m (b :: s) < (2 ^ m) ^ (s.length + 1) := by
        have h := nt_lt m (b :: s)
        rwa [List.length_cons] at h
      rw [nt_cons m a (b :: s), nt_cons m (f a b) (a :: s), List.length_cons, List.length_cons]
      have hleft : a.val * (2 ^ m) ^ (s.length + 1) + nt m (b :: s) <
          (a.val + 1) * (2 ^ m) ^ (s.length + 1) := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left hb _
      have hright : (a.val + 1) * (2 ^ m) ^ (s.length + 1) ≤
          (f a b).val * (2 ^ m) ^ (s.length + 1) + nt m (a :: s) := by
        have h1 : (a.val + 1) * (2 ^ m) ^ (s.length + 1) ≤
            (f a b).val * (2 ^ m) ^ (s.length + 1) :=
          Nat.mul_le_mul (by omega) (le_refl _)
        omega
      exact lt_of_lt_of_le hleft hright
  | tail a h ih =>
      intro hno
      have hih := ih (fun b hb => hno b (by simp [hb]))
      rw [nt_cons, nt_cons, move_len h]
      exact Nat.add_lt_add_left hih _

/-- Along a word that ends below the top, the value strictly grows and the list avoids the top. -/
theorem word_aux {m : ℕ} {f : A m → A m → A m} (hf : Laver m f) :
    ∀ (k : ℕ) (u v : List (A m)), Word f k u v → (∀ a ∈ v, a.val + 1 < 2 ^ m) →
      (∀ a ∈ u, a.val + 1 < 2 ^ m) ∧ nt m u + k ≤ nt m v := by
  intro k u v hw
  induction hw with
  | nil s => intro hfin; exact ⟨hfin, by omega⟩
  | cons hm hw ih =>
      intro hfin
      have hrest := ih hfin
      have hleft := move_notop hf hm hrest.1
      have hmono := move_num hf hm hleft
      exact ⟨hleft, by omega⟩

theorem word_len {m : ℕ} {f : A m → A m → A m} :
    ∀ {k : ℕ} {u v : List (A m)}, Word f k u v → u.length = v.length := by
  intro k u v hw
  induction hw with
  | nil s => rfl
  | cons hm hw ih => rw [move_len hm, ih]

end LTS232876

open LTS232876

theorem OMA.solution : type_of% @OMA.S_mo_232876.main := by
  intro n m f hf k s t hlen hword hfin
  have hkey := LTS232876.word_aux hf k s t hword hfin
  have hlen2 : t.length = n + 1 := by
    rw [← LTS232876.word_len hword, hlen]
  have hnt : LTS232876.nt m t < (2 ^ m) ^ (n + 1) := by
    have h := LTS232876.nt_lt m t
    rw [hlen2] at h
    exact h
  have hk : k ≤ LTS232876.nt m t := by omega
  omega
