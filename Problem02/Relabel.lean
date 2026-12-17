/-
S.A.I.L. Problem 02. Supplement to the Stage 2 return.
Transport round schedules along a transposition of labels and prove
the one-task threshold for any member of the equal-gap class.
-/
import Problem02.Theorems

namespace Problem02

/-- Transport a round word along a self-inverse renaming. -/
theorem rename_round {α : Type} [Fintype α] [DecidableEq α] {k n : ℕ}
    {f g : α → ℕ} (σ : α → α) (hinv : ∀ t, σ (σ t) = t)
    (hfg : ∀ t, g (σ t) = f t)
    (h : ∃ w : ℕ → α, IsSchedule k n f w ∧ IsRound k n w) :
    ∃ w : ℕ → α, IsSchedule k n g w ∧ IsRound k n w := by
  obtain ⟨w, hS, hR⟩ := h
  have he : ∀ x y, σ x = y ↔ x = σ y := by
    intro x y
    constructor
    · intro e
      rw [← e, hinv]
    · intro e
      rw [e, hinv]
  refine ⟨fun p => σ (w p), ⟨?_, ?_⟩, ?_⟩
  · intro t
    simp only [he]
    exact hS.count (σ t)
  · intro p q hpq hq heq
    rw [hfg]
    apply hS.gap p q hpq hq
    exact ((he _ _).mp heq).trans (hinv _)
  · intro r hr t
    obtain ⟨c, hc, hw⟩ := hR r hr (σ t)
    exact ⟨c, hc, (he _ _).mpr hw⟩

/-- The exceptional requirement can be assigned to any task of the
original family whose requirement equals d. All other entries stay fixed. -/
theorem corollary2_any {k n : ℕ} (h : InRange k n) (i : Fin n)
    (hi : kReq k n (kD k n) i = kD k n) (a : ℕ) :
    (∃ w : ℕ → Fin n,
      IsSchedule k n (fun t => if t = i then a else kReq k n (kD k n) t) w ∧
      IsRound k n w) ↔ a ≤ kD k n - 1 := by
  let A : Fin n := ⟨1, by unfold InRange at h; omega⟩
  let σ : Fin n → Fin n := fun t => if t = A then i else if t = i then A else t
  let g : Fin n → ℕ := fun t => if t = i then a else kReq k n (kD k n) t
  have inv : ∀ t, σ (σ t) = t := by
    intro t
    by_cases hAi : A = i
    · by_cases ht : t = i <;> simp [σ, hAi, ht]
    by_cases hA : t = A
    · simp [σ, hA, Ne.symm hAi]
    by_cases hit : t = i
    · simp [σ, hit, Ne.symm hAi]
    simp [σ, hA, hit]
  have away : ∀ t : Fin n, t ≠ A → kReq k n a t = kReq k n (kD k n) t := by
    intro t ht
    have hv : t.val ≠ 1 := fun e => ht (Fin.ext e)
    simp [kReq, hv]
  have key : ∀ t, g (σ t) = kReq k n a t := by
    intro t
    by_cases hA : t = A
    · simp [σ, hA, g, A, kReq]
    rw [away t hA]
    by_cases hit : t = i
    · subst t
      rw [hi]
      simp [g, σ, hA, Ne.symm hA, show kReq k n (kD k n) A = kD k n by simp [A, kReq]]
    simp [g, σ, hit, hA]
  rw [← corollary2_kn h a]
  constructor
  · exact rename_round σ inv (fun t => by rw [← key (σ t), inv])
  · exact rename_round σ inv key

/-- The same one-task threshold for literal windows of length at most kn. -/
theorem corollary2_any_window {k n : ℕ} (h : InRange k n) (i : Fin n)
    (hi : kReq k n (kD k n) i = kD k n) {a : ℕ} (ha : a ≤ k * n) :
    (∃ w : ℕ → Fin n,
      IsWindowSchedule k n (fun t => if t = i then a else kReq k n (kD k n) t) w ∧
      IsRound k n w) ↔ a ≤ kD k n - 1 := by
  have cap : ∀ t, (if t = i then a else kReq k n (kD k n) t) ≤ k * n := by
    intro t
    split
    · exact ha
    · exact ((theorem1 h).1 t).2
  rw [← corollary2_any h i hi a]
  exact exists_congr fun w => and_congr_left' (window_iff cap w)

end Problem02

#print axioms Problem02.rename_round
#print axioms Problem02.corollary2_any
#print axioms Problem02.corollary2_any_window
