/-
S.A.I.L. Problem 02, Lean build Stage 1 (Claude).
From words to rows: long tasks occur once per row; the lower bound for
every schedule; repeating a permutation when no task is strict; and the
lower bound for every counterexample to the round property.
-/
import Problem02.Rows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs

namespace Problem02

open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {k n : ℕ} {f : α → ℕ} {w : ℕ → α}

lemma row_lt {r c : ℕ} (hr : r < k) (hc : c < n) : r * n + c < k * n := by
  have : (r + 1) * n ≤ k * n := Nat.mul_le_mul_right n hr
  nlinarith

/-- A long task occurs at most once in a row. -/
lemma long_unique (hS : IsSchedule k n f w) {t : α} (ht : n ≤ f t) {r c₁ c₂ : ℕ}
    (hr : r < k) (h₁ : c₁ < n) (h₂ : c₂ < n) (e₁ : w (r * n + c₁) = t)
    (e₂ : w (r * n + c₂) = t) : c₁ = c₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hS.gap (r * n + c₁) (r * n + c₂) (by omega) (row_lt hr h₂) (by rw [e₁, e₂])
    rw [e₁] at this
    omega
  · have := hS.gap (r * n + c₂) (r * n + c₁) (by omega) (row_lt hr h₁) (by rw [e₁, e₂])
    rw [e₂] at this
    omega

/-- A long task occurs in every row (k visits, at most one per row). -/
lemma long_exists (hS : IsSchedule k n f w) (hn : 0 < n) {t : α} (ht : n ≤ f t) {r : ℕ}
    (hr : r < k) : ∃ c, c < n ∧ w (r * n + c) = t := by
  set P := (range (k * n)).filter (fun p => w p = t) with hP
  have hinj : Set.InjOn (fun p => p / n) P := by
    intro p hp p' hp' hpp
    simp only [hP, coe_filter, mem_range, Set.mem_setOf_eq] at hp hp'
    simp only at hpp
    have hrow : p / n < k := (Nat.div_lt_iff_lt_mul hn).2 hp.1
    have e1 : (p / n) * n + p % n = p := by rw [mul_comm]; exact Nat.div_add_mod p n
    have e2 : (p / n) * n + p' % n = p' := by rw [hpp, mul_comm]; exact Nat.div_add_mod p' n
    have := long_unique hS ht hrow (Nat.mod_lt p hn) (Nat.mod_lt p' hn)
      (by rw [e1]; exact hp.2) (by rw [e2]; exact hp'.2)
    omega
  have himg : P.image (fun p => p / n) ⊆ range k := by
    intro x hx
    simp only [mem_image, hP, mem_filter, mem_range] at hx
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx
    simpa using (Nat.div_lt_iff_lt_mul hn).2 hp
  have hcardimg : (P.image (fun p => p / n)).card = k := by
    rw [card_image_of_injOn hinj, hP, hS.count t]
  have heq : P.image (fun p => p / n) = range k :=
    eq_of_subset_of_card_le himg (by rw [hcardimg, card_range])
  have hrk : r ∈ P.image (fun p => p / n) := by rw [heq]; simpa using hr
  simp only [mem_image, hP, mem_filter, mem_range] at hrk
  obtain ⟨p, ⟨_, hpt⟩, hpr⟩ := hrk
  refine ⟨p % n, Nat.mod_lt p hn, ?_⟩
  have : r * n + p % n = p := by rw [← hpr, mul_comm]; exact Nat.div_add_mod p n
  rw [this]; exact hpt

/-- The column of `t` in row `r`, when `t` occurs there. -/
noncomputable def colOf (n : ℕ) (w : ℕ → α) (r : ℕ) (t : α) : ℕ :=
  if h : ∃ c, c < n ∧ w (r * n + c) = t then Classical.choose h else 0

lemma colOf_spec {r : ℕ} {t : α} (h : ∃ c, c < n ∧ w (r * n + c) = t) :
    colOf n w r t < n ∧ w (r * n + colOf n w r t) = t := by
  unfold colOf
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma step_of_cols (hS : IsSchedule k n f w) {r : ℕ} (hr : r + 1 < k) {t : α} {c d : ℕ}
    (hc : c < n) (hd : d < n) (e₁ : w (r * n + c) = t) (e₂ : w ((r + 1) * n + d) = t) :
    f t + c ≤ n + d := by
  have hlt : r * n + c < (r + 1) * n + d := by nlinarith
  have := hS.gap (r * n + c) ((r + 1) * n + d) hlt (row_lt hr hd) (by rw [e₁, e₂])
  rw [e₁] at this
  have h2 : (r + 1) * n + d - (r * n + c) = n + d - c := by
    rw [Nat.succ_mul]; omega
  omega

/-- The rows of any schedule give row data for the long tasks. -/
lemma rowData_of_schedule (hS : IsSchedule k n f w) (hn : 0 < n) :
    RowData k n f (colOf n w) where
  lt r hr t ht := (colOf_spec (long_exists hS hn ht hr)).1
  inj r hr t u ht hu htu := by
    have h1 := (colOf_spec (long_exists hS hn ht hr)).2
    have h2 := (colOf_spec (long_exists hS hn hu hr)).2
    rw [htu] at h1
    rw [← h1, h2]
  step r hr t ht := by
    have h1 := colOf_spec (long_exists hS hn ht (r := r) (by omega))
    have h2 := colOf_spec (long_exists hS hn ht hr)
    exact step_of_cols hS hr h1.1 h2.1 h1.2 h2.2

/-- Every schedule has exactly `n` tasks: `k` visits each fill `k*n` positions. -/
lemma card_of_schedule (hk : 1 ≤ k) (hS : IsSchedule k n f w) : Fintype.card α = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := w) (s := range (k * n))
    (t := (univ : Finset α)) (by intro p _; simp)
  simp only [card_range, hS.count, sum_const, card_univ, smul_eq_mul] at h
  have h2 : k * n = k * Fintype.card α := by rw [h, mul_comm]
  exact (Nat.eq_of_mul_eq_mul_left (by omega) h2).symm

/-- **Lower bound.** In any schedule for an instance with a strict task, at least
`k - 1` tasks are short. -/
theorem lower_bound (hk : 1 ≤ k) (hS : IsSchedule k n f w)
    {x : α} (hx : n < f x) : k - 1 ≤ (shortSet n f).card := by
  have hcard := card_of_schedule hk hS
  have hn : 0 < n := by
    rw [← hcard]; exact Fintype.card_pos_iff.2 ⟨x⟩
  exact lower_bound_rows hcard (rowData_of_schedule hS hn) hk hx

/-- With no strict task, repeating any permutation is a round schedule. -/
theorem round_of_no_strict (hcard : Fintype.card α = n) (hn : 0 < n) (hf : ∀ t, f t ≤ n) :
    ∃ w : ℕ → α, IsSchedule k n f w ∧ IsRound k n w := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let w : ℕ → α := fun p => e.symm ⟨p % n, Nat.mod_lt p hn⟩
  have hw : ∀ p t, w p = t ↔ p % n = (e t : ℕ) := by
    intro p t
    constructor
    · intro h; rw [← h]; simp [w]
    · intro h
      have : (⟨p % n, Nat.mod_lt p hn⟩ : Fin n) = e t := Fin.ext h
      simp only [w, this, Equiv.symm_apply_apply]
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro t
    have hset : (range (k * n)).filter (fun p => w p = t) =
        (range k).image (fun r => r * n + (e t : ℕ)) := by
      ext p
      simp only [mem_filter, mem_range, mem_image, hw]
      constructor
      · rintro ⟨hp, hmod⟩
        refine ⟨p / n, (Nat.div_lt_iff_lt_mul hn).2 hp, ?_⟩
        rw [← hmod, mul_comm]; exact Nat.div_add_mod p n
      · rintro ⟨r, hr, rfl⟩
        refine ⟨row_lt hr (e t).isLt, ?_⟩
        rw [Nat.mul_comm, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (e t).isLt
    rw [hset, card_image_of_injective, card_range]
    intro a b hab
    simp only at hab
    have : a * n = b * n := by omega
    exact Nat.eq_of_mul_eq_mul_right hn this
  · intro p q hpq hq hwq
    have hm : p % n = q % n := by
      have h1 := (hw p (w p)).1 rfl
      have h2 := (hw q (w p)).1 hwq.symm
      omega
    have hdvd : n ∣ q - p := by
      apply Nat.dvd_of_mod_eq_zero
      exact Nat.sub_mod_eq_zero_of_mod_eq hm.symm
    have := Nat.le_of_dvd (by omega) hdvd
    have := hf (w p)
    omega
  · intro r hr t
    refine ⟨(e t : ℕ), (e t).isLt, ?_⟩
    rw [hw, Nat.mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (e t).isLt

/-- **Every counterexample has at least `k - 1` short tasks** (Theorem 1, lower half):
an instance that has a schedule but no round schedule has at least `k - 1` tasks with
requirement below `n`. (The number of tasks is `n`, by `card_of_schedule`.) -/
theorem counterexample_short (hk : 1 ≤ k)
    (hsched : ∃ w : ℕ → α, IsSchedule k n f w)
    (hnoround : ¬ ∃ w : ℕ → α, IsSchedule k n f w ∧ IsRound k n w) :
    k - 1 ≤ (shortSet n f).card := by
  obtain ⟨w, hw⟩ := hsched
  have hcard := card_of_schedule hk hw
  have hn : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.2 ⟨w 0⟩
  by_cases hs : ∃ x, n < f x
  · obtain ⟨x, hx⟩ := hs
    exact lower_bound hk hw hx
  · push_neg at hs
    exact absurd (round_of_no_strict hcard hn hs) hnoround

/-- A round schedule given as a word yields the position model. -/
lemma roundPos_of_word (hS : IsSchedule k n f w) (hR : IsRound k n w) :
    IsRoundPos k n f (colOf n w) where
  lt r hr t := (colOf_spec (hR r hr t)).1
  inj r hr t u htu := by
    have h1 := (colOf_spec (hR r hr t)).2
    have h2 := (colOf_spec (hR r hr u)).2
    rw [htu] at h1
    rw [← h1, h2]
  step r hr t := by
    have h1 := colOf_spec (hR r (by omega) t)
    have h2 := colOf_spec (hR (r + 1) hr t)
    exact step_of_cols hS hr h1.1 h2.1 h1.2 h2.2

end Problem02
