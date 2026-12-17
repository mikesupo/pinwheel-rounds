/-
S.A.I.L. Problem 02, Lean build Stage 1 (Claude).
Abstract row data for long tasks and the counting step of Section 2:
the number of short slots before a strict task rises by at least one
at every transition.
-/
import Problem02.Defs

namespace Problem02

open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Columns of the long tasks, row by row: in range, injective, and moving by
at least `f t - n` to the next row. -/
structure RowData (k n : ℕ) (f : α → ℕ) (col : ℕ → α → ℕ) : Prop where
  lt : ∀ r < k, ∀ t, n ≤ f t → col r t < n
  inj : ∀ r < k, ∀ t u, n ≤ f t → n ≤ f u → col r t = col r u → t = u
  step : ∀ r, r + 1 < k → ∀ t, n ≤ f t → f t + col r t ≤ n + col (r + 1) t

/-- Long tasks in row `r` lying in columns `< c`. -/
def Lc (n : ℕ) (f : α → ℕ) (col : ℕ → α → ℕ) (r c : ℕ) : ℕ :=
  ((longSet n f).filter (fun t => col r t < c)).card

variable {k n : ℕ} {f : α → ℕ} {col : ℕ → α → ℕ}

lemma mem_longSet {t : α} : t ∈ longSet n f ↔ n ≤ f t := by
  simp [longSet]

lemma Lc_le (h : RowData k n f col) {r : ℕ} (hr : r < k) (c : ℕ) :
    Lc n f col r c ≤ c := by
  unfold Lc
  have := Finset.card_le_card_of_injOn (col r) (t := range c)
    (s := (longSet n f).filter (fun t => col r t < c))
    (by
      intro t ht
      simp only [mem_filter, mem_longSet] at ht
      simpa using ht.2)
    (by
      intro t ht u hu htu
      simp only [coe_filter, Set.mem_setOf_eq, mem_longSet] at ht hu
      exact h.inj r hr t u ht.1 hu.1 htu)
  simpa using this

/-- At least `#long - (n - c)` long tasks lie before column `c`. -/
lemma Lc_ge (h : RowData k n f col) {r : ℕ} (hr : r < k) (c : ℕ) :
    (longSet n f).card ≤ Lc n f col r c + (n - c) := by
  unfold Lc
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := longSet n f) (fun t => col r t < c)
  have hrest : ((longSet n f).filter (fun t => ¬ col r t < c)).card ≤ n - c := by
    have := Finset.card_le_card_of_injOn (col r) (t := Ico c n)
      (s := (longSet n f).filter (fun t => ¬ col r t < c))
      (by
        intro t ht
        simp only [mem_filter, mem_longSet, not_lt] at ht
        simp only [mem_Ico]
        exact ⟨ht.2, h.lt r hr t ht.1⟩)
      (by
        intro t ht u hu htu
        simp only [coe_filter, Set.mem_setOf_eq, mem_longSet] at ht hu
        exact h.inj r hr t u ht.1 hu.1 htu)
    simpa using this
  omega

/-- The count of short slots before column `c`, written through the long tasks. -/
def cnt (n : ℕ) (f : α → ℕ) (col : ℕ → α → ℕ) (r c : ℕ) : ℕ := c - Lc n f col r c

/-- Every row has at most `#short` short slots before any column `c ≤ n`. -/
lemma cnt_le_short (hcard : Fintype.card α = n) (h : RowData k n f col) {r : ℕ} (hr : r < k)
    {c : ℕ} (hc : c ≤ n) : cnt n f col r c ≤ (shortSet n f).card := by
  unfold cnt
  have h1 := Lc_ge h hr c
  have h2 := short_add_long n f
  omega

/-- Section 2, the step: a strict task gains at least one short slot before it
at every transition. -/
lemma cnt_step (h : RowData k n f col) {r : ℕ} (hr : r + 1 < k) {x : α} (hx : n < f x) :
    cnt n f col r (col r x) + 1 ≤ cnt n f col (r + 1) (col (r + 1) x) := by
  unfold cnt
  set p := col r x with hp
  set q := col (r + 1) x with hq
  have hxl : n ≤ f x := le_of_lt hx
  have hpq : p + 1 ≤ q := by
    have := h.step r hr x hxl
    omega
  have hr0 : r < k := by omega
  have hLp := Lc_le h hr0 p
  have hLq := Lc_le h hr q
  -- long tasks before q in row r+1 are, in row r, before p or strictly between p and q
  have key : Lc n f col (r + 1) q ≤ Lc n f col r p + (q - p - 1) := by
    unfold Lc
    have hsub : (longSet n f).filter (fun t => col (r + 1) t < q) ⊆
        (longSet n f).filter (fun t => col r t < p) ∪
        (longSet n f).filter (fun t => p < col r t ∧ col r t < q) := by
      intro t ht
      simp only [mem_filter, mem_longSet] at ht
      have hmono : col r t ≤ col (r + 1) t := by
        have := h.step r hr t ht.1
        omega
      rcases lt_trichotomy (col r t) p with hlt | heq | hgt
      · exact mem_union_left _ (by simp [mem_filter, mem_longSet, ht.1, hlt])
      · exfalso
        have : t = x := h.inj r hr0 t x ht.1 hxl heq
        subst this
        omega
      · exact mem_union_right _ (by
          simp only [mem_filter, mem_longSet]
          exact ⟨ht.1, hgt, lt_of_le_of_lt hmono ht.2⟩)
    have hmid : ((longSet n f).filter (fun t => p < col r t ∧ col r t < q)).card
        ≤ q - p - 1 := by
      have := Finset.card_le_card_of_injOn (col r) (t := Ioo p q)
        (s := (longSet n f).filter (fun t => p < col r t ∧ col r t < q))
        (by
          intro t ht
          simp only [mem_filter, mem_longSet] at ht
          simp only [mem_Ioo]
          exact ht.2)
        (by
          intro t ht u hu htu
          simp only [coe_filter, Set.mem_setOf_eq, mem_longSet] at ht hu
          exact h.inj r hr0 t u ht.1 hu.1 htu)
      simp only [Nat.card_Ioo] at this
      omega
    calc ((longSet n f).filter (fun t => col (r + 1) t < q)).card
        ≤ ((longSet n f).filter (fun t => col r t < p) ∪
            (longSet n f).filter (fun t => p < col r t ∧ col r t < q)).card :=
          card_le_card hsub
      _ ≤ ((longSet n f).filter (fun t => col r t < p)).card +
            ((longSet n f).filter (fun t => p < col r t ∧ col r t < q)).card :=
          card_union_le _ _
      _ ≤ _ := by omega
  omega

/-- The count before a strict task is at least its row index. -/
lemma cnt_ge_row (h : RowData k n f col) {x : α} (hx : n < f x) :
    ∀ r, r < k → r ≤ cnt n f col r (col r x) := by
  intro r
  induction r with
  | zero => intro _; exact Nat.zero_le _
  | succ r ih =>
    intro hr
    have := cnt_step h hr hx
    have := ih (by omega)
    omega

/-- Lower bound (Section 2): with a strict task, `k - 1 ≤ #short`. -/
theorem lower_bound_rows (hcard : Fintype.card α = n) (h : RowData k n f col) (hk : 1 ≤ k)
    {x : α} (hx : n < f x) : k - 1 ≤ (shortSet n f).card := by
  have h1 := cnt_ge_row h hx (k - 1) (by omega)
  have h2 := cnt_le_short hcard h (r := k - 1) (by omega)
    (c := col (k - 1) x) (le_of_lt (h.lt (k - 1) (by omega) x (le_of_lt hx)))
  omega

end Problem02
