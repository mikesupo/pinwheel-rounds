/-
S.A.I.L. Problem 02, Lean build Stage 1 (Claude).
Definitions: schedules as words, rounds, and the round model by positions.

Conventions. Rows and columns are numbered from 0. A word is a function
`w : ℕ → α` read on positions `0 .. k*n - 1`; row `r` is the block
`r*n .. r*n + n - 1`. Requirements are natural numbers `f t`.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace Problem02

open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Tasks with requirement below the row length `n` ("short"). -/
def shortSet (n : ℕ) (f : α → ℕ) : Finset α := univ.filter (fun t => f t < n)

/-- Tasks with requirement at least `n` ("long"). -/
def longSet (n : ℕ) (f : α → ℕ) : Finset α := univ.filter (fun t => n ≤ f t)

/-- Tasks with requirement above `n` ("strict"). -/
def strictSet (n : ℕ) (f : α → ℕ) : Finset α := univ.filter (fun t => n < f t)

/-- A schedule for `k` visits: a word of length `k*n` in which every task occurs
exactly `k` times and any two visits of the same task at positions `p < q` satisfy
`f t ≤ q - p`. (For visits this is the same as asking it for consecutive visits,
since distances add up.) -/
structure IsSchedule (k n : ℕ) (f : α → ℕ) (w : ℕ → α) : Prop where
  count : ∀ t, ((range (k * n)).filter (fun p => w p = t)).card = k
  gap : ∀ p q, p < q → q < k * n → w p = w q → f (w p) ≤ q - p

/-- A round schedule: every task occurs in every row. -/
def IsRound (k n : ℕ) (w : ℕ → α) : Prop :=
  ∀ r < k, ∀ t, ∃ c < n, w (r * n + c) = t

/-- The round model by positions: `pos r t` is the column of task `t` in row `r`;
each row is injective, and consecutive visits (rows `r`, `r+1`) are at distance
`n + pos (r+1) t - pos r t ≥ f t`. -/
structure IsRoundPos (k n : ℕ) (f : α → ℕ) (pos : ℕ → α → ℕ) : Prop where
  lt : ∀ r < k, ∀ t, pos r t < n
  inj : ∀ r < k, Function.Injective (pos r)
  step : ∀ r, r + 1 < k → ∀ t, f t + pos r t ≤ n + pos (r + 1) t

lemma short_add_long (n : ℕ) (f : α → ℕ) :
    (shortSet n f).card + (longSet n f).card = Fintype.card α := by
  unfold shortSet longSet
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset α)) (fun t => f t < n)
  simp only [not_lt] at h
  simpa using h

end Problem02
