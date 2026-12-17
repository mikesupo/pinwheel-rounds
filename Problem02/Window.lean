/-
S.A.I.L. Problem 02, Lean build Stage 2 (Claude).
The manuscript's Definition 2 read literally (windows of `f t` consecutive positions inside
the word hold at most one visit of `t`), and its equivalence with the gap form `IsSchedule`
of Stage 1 when every requirement is at most `k*n`. Above `k*n` the window form says
nothing about `t`, while the gap form forbids a second visit; the two then differ.
-/
import Problem02.Defs

namespace Problem02

open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Definition 2, literal: a word of length `k*n` in which every task occurs exactly `k`
times and every window of `f t` consecutive positions inside the word holds at most one
visit of `t`. -/
def IsWindowSchedule (k n : ℕ) (f : α → ℕ) (w : ℕ → α) : Prop :=
  (∀ t, ((range (k * n)).filter (fun p => w p = t)).card = k) ∧
  ∀ t i, i + f t ≤ k * n → ((Ico i (i + f t)).filter (fun p => w p = t)).card ≤ 1

/-- **Window form = gap form** when every requirement is at most `k*n`. -/
theorem window_iff {k n : ℕ} {f : α → ℕ} (hf : ∀ t, f t ≤ k * n) (w : ℕ → α) :
    IsWindowSchedule k n f w ↔ IsSchedule k n f w := by
  constructor
  · rintro ⟨hc, hw⟩
    refine ⟨hc, fun p q hpq hq he => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hft := hf (w p)
    have h1 := hw (w p) (min p (k * n - f (w p))) (by omega)
    have hp : p ∈ (Ico (min p (k * n - f (w p))) (min p (k * n - f (w p)) + f (w p))).filter
        (fun x => w x = w p) := by
      simp only [mem_filter, mem_Ico, and_true]; omega
    have hq' : q ∈ (Ico (min p (k * n - f (w p))) (min p (k * n - f (w p)) + f (w p))).filter
        (fun x => w x = w p) := by
      simp only [mem_filter, mem_Ico]; exact ⟨by omega, he.symm⟩
    have := Finset.card_le_one.1 h1 p hp q hq'
    omega
  · rintro ⟨hc, hg⟩
    refine ⟨hc, fun t i hi => ?_⟩
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [mem_filter, mem_Ico] at hp hq
    rcases Nat.lt_trichotomy p q with h | h | h
    · have := hg p q h (by omega) (by rw [hp.2, hq.2])
      rw [hp.2] at this; omega
    · exact h
    · have := hg q p h (by omega) (by rw [hp.2, hq.2])
      rw [hq.2] at this; omega

end Problem02
