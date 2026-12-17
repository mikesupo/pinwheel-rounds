/-
S.A.I.L. Problem 02, Lean build Stage 1 (Claude).
The family of Theorem 1, on the task set `Fin n`, and its round obstruction.

Parameters `m b e` (the manuscript has `m = k - 2`, `n = m + (m+1)b + e`, `0 ≤ e ≤ m`,
`d = m + b + e + 1 = n - mb + 1`). Tasks by index:
  0            T, requirement 2
  1            A, requirement a (a = d in the family)
  2 .. m       the other m - 1 tasks of requirement d (B, C, E_i)
  m+1 .. n-m-1 F_i, requirement n
  n-m .. n-2   X_i, requirement n + 1
  n-1          Z, requirement n + b
The obstruction below needs only `1 ≤ m` and `1 ≤ b`; the manuscript's ranges
(k = 5 with n ≥ 15, k ≥ 6 with n ≥ 3k - 4) are needed only for the schedules.
-/
import Problem02.NoRounds
import Mathlib.Tactic.Ring

namespace Problem02

open Finset

set_option linter.unusedSectionVars false

/-- Number of tasks (row length). -/
def famN (m b e : ℕ) : ℕ := m + (m + 1) * b + e

/-- The middle requirement `d = n - mb + 1`. -/
def famD (m b e : ℕ) : ℕ := m + b + e + 1

/-- Requirements of the family, with `a` the requirement of A (index 1). -/
def famReq (m b e a : ℕ) (i : Fin (famN m b e)) : ℕ :=
  if (i : ℕ) = 0 then 2
  else if (i : ℕ) = 1 then a
  else if (i : ℕ) ≤ m then famD m b e
  else if (i : ℕ) + m < famN m b e then famN m b e
  else if (i : ℕ) + 1 < famN m b e then famN m b e + 1
  else famN m b e + b

lemma famD_add (m b e : ℕ) : famD m b e + m * b = famN m b e + 1 := by
  unfold famD famN; ring

lemma card_fin_filter (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun i : Fin N => P i.val)).card = ((range N).filter P).card := by
  have h := card_image_of_injective (univ.filter (fun i : Fin N => P i.val)) Fin.val_injective
  rw [← h]
  congr 1
  ext x
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩

lemma IsSchedule.mono {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ} {f g : α → ℕ}
    {w : ℕ → α} (hS : IsSchedule k n g w) (hfg : ∀ t, f t ≤ g t) : IsSchedule k n f w :=
  ⟨hS.count, fun p q hpq hq he => le_trans (hfg _) (hS.gap p q hpq hq he)⟩

section Fam

variable {m b e : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b)
include hm hb

lemma fam_facts : 2 * m + 1 ≤ famN m b e ∧ famD m b e ≤ famN m b e ∧ 2 < famN m b e ∧
    1 ≤ m * b := by
  have h1 : m + 1 ≤ (m + 1) * b := Nat.le_mul_of_pos_right _ hb
  have h2 : 1 ≤ m * b := Nat.mul_pos hm hb
  have h3 := famD_add m b e
  unfold famN at h3 ⊢
  refine ⟨by omega, by omega, by omega, h2⟩

/-- The strict tasks are exactly the last `m` indices. -/
lemma fam_strict_iff (i : Fin (famN m b e)) :
    famN m b e < famReq m b e (famD m b e) i ↔ famN m b e ≤ (i : ℕ) + m := by
  obtain ⟨f1, f2, f3, f4⟩ := fam_facts (e := e) hm hb
  have hi := i.isLt
  unfold famReq
  split_ifs <;> omega

lemma fam_strict_card : (strictSet (famN m b e) (famReq m b e (famD m b e))).card = m := by
  obtain ⟨f1, f2, f3, f4⟩ := fam_facts (e := e) hm hb
  have e1 : strictSet (famN m b e) (famReq m b e (famD m b e)) =
      univ.filter (fun i : Fin (famN m b e) => famN m b e ≤ (i : ℕ) + m) := by
    unfold strictSet
    exact filter_congr (fun i _ => fam_strict_iff hm hb i)
  have c := card_fin_filter (famN m b e) (fun x => famN m b e ≤ x + m)
  beta_reduce at c
  rw [e1, c]
  have e2 : (range (famN m b e)).filter (fun i => famN m b e ≤ i + m) =
      Ico (famN m b e - m) (famN m b e) := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [e2, Nat.card_Ico]
  omega

/-- The short tasks lie among the first `m + 1` indices. -/
lemma fam_short_sub : shortSet (famN m b e) (famReq m b e (famD m b e)) ⊆
    univ.filter (fun i : Fin (famN m b e) => (i : ℕ) ≤ m) := by
  obtain ⟨f1, f2, f3, f4⟩ := fam_facts (e := e) hm hb
  intro i hi
  simp only [shortSet, mem_filter, mem_univ, true_and] at hi ⊢
  have hlt := i.isLt
  revert hi
  unfold famReq
  split_ifs <;> omega

lemma fam_short_le : (shortSet (famN m b e) (famReq m b e (famD m b e))).card ≤ m + 1 := by
  obtain ⟨f1, f2, f3, f4⟩ := fam_facts (e := e) hm hb
  have h := card_le_card (fam_short_sub (e := e) hm hb)
  have c := card_fin_filter (famN m b e) (fun x => x ≤ m)
  beta_reduce at c
  rw [c] at h
  have e2 : (range (famN m b e)).filter (fun i => i ≤ m) = range (m + 1) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [e2, card_range] at h
  exact h

/-- With `2 ≤ m*b` (so `d < n`) the family has exactly `m + 1 = k - 1` short tasks. -/
lemma fam_short_card (h2 : 2 ≤ m * b) :
    (shortSet (famN m b e) (famReq m b e (famD m b e))).card = m + 1 := by
  obtain ⟨f1, f2, f3, f4⟩ := fam_facts (e := e) hm hb
  have h3 := famD_add m b e
  have e1 : shortSet (famN m b e) (famReq m b e (famD m b e)) =
      univ.filter (fun i : Fin (famN m b e) => (i : ℕ) ≤ m) := by
    unfold shortSet
    apply filter_congr
    intro i _
    have hlt := i.isLt
    unfold famReq
    split_ifs <;> omega
  have c := card_fin_filter (famN m b e) (fun x => x ≤ m)
  beta_reduce at c
  rw [e1, c]
  have e2 : (range (famN m b e)).filter (fun i => i ≤ m) = range (m + 1) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [e2, card_range]

/-- **The family has no round schedule** (Theorem 1, Section 2), for every `m ≥ 1`,
`b ≥ 1` and `e`; in the manuscript's notation `k = m + 2`. -/
theorem family_no_round :
    ¬ ∃ w : ℕ → Fin (famN m b e),
      IsSchedule (m + 2) (famN m b e) (famReq m b e (famD m b e)) w ∧
      IsRound (m + 2) (famN m b e) w := by
  rintro ⟨w, hS, hR⟩
  obtain ⟨f1, f2, f3, f4⟩ := fam_facts (e := e) hm hb
  have h3 := famD_add m b e
  have hscard := fam_strict_card (e := e) hm hb
  let z : Fin (famN m b e) := ⟨famN m b e - 1, by omega⟩
  let T : Fin (famN m b e) := ⟨0, by omega⟩
  have hzf : famReq m b e (famD m b e) z = famN m b e + b := by
    show famReq m b e (famD m b e) ⟨famN m b e - 1, _⟩ = _
    unfold famReq
    simp only
    split_ifs <;> omega
  refine no_round_pos (k := m + 2) (Fintype.card_fin _) (by have := fam_short_le (e := e) hm hb; omega)
    (by omega) (b := b) (z := z) (T := T) (by omega) (by omega) ?_
    ⟨colOf (famN m b e) w, roundPos_of_word hS hR⟩
  intro t ht htT
  rw [hscard]
  have hval : (t : ℕ) ≠ 0 := fun h => htT (Fin.ext h)
  have hlt := t.isLt
  revert ht
  unfold famReq
  split_ifs <;> omega

/-- **Corollary 2, upper half.** Raising A's requirement to any `a ≥ d` keeps the family
without a round schedule. -/
theorem family_no_round_ge {a : ℕ} (ha : famD m b e ≤ a) :
    ¬ ∃ w : ℕ → Fin (famN m b e),
      IsSchedule (m + 2) (famN m b e) (famReq m b e a) w ∧
      IsRound (m + 2) (famN m b e) w := by
  rintro ⟨w, hS, hR⟩
  refine family_no_round (e := e) hm hb ⟨w, hS.mono ?_, hR⟩
  intro i
  unfold famReq
  split_ifs <;> omega

/-- Summary for Theorem 1 at `k = m + 2`: the family has no round schedule and exactly
`k - 1` short tasks, and no counterexample (any task type, same `k` and `n`) has fewer.
That the family has a schedule is the construction of Section 3, not part of Stage 1. -/
theorem family_minimal (h2 : 2 ≤ m * b) :
    (¬ ∃ w : ℕ → Fin (famN m b e),
      IsSchedule (m + 2) (famN m b e) (famReq m b e (famD m b e)) w ∧
      IsRound (m + 2) (famN m b e) w) ∧
    (shortSet (famN m b e) (famReq m b e (famD m b e))).card = (m + 2) - 1 ∧
    ∀ (β : Type) [Fintype β] [DecidableEq β] (g : β → ℕ),
      (∃ w : ℕ → β, IsSchedule (m + 2) (famN m b e) g w) →
      (¬ ∃ w : ℕ → β, IsSchedule (m + 2) (famN m b e) g w ∧ IsRound (m + 2) (famN m b e) w) →
      (m + 2) - 1 ≤ (shortSet (famN m b e) g).card := by
  refine ⟨family_no_round hm hb, ?_, ?_⟩
  · rw [fam_short_card hm hb h2]; omega
  · intro β _ _ g hs hn
    exact counterexample_short (by omega) hs hn

end Fam

end Problem02
