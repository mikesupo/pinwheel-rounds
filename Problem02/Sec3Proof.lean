/-
S.A.I.L. Problem 02, Lean build Stage 2 (Claude).
Section 3: the visits lie in the word, the inverse names every position, the gaps hold,
and the last row is a permutation. Reversed: a schedule with a permutation first row.
-/
import Problem02.Sec3

namespace Problem02

set_option linter.unusedSectionVars false

variable {m b e : ℕ}

/-- What the inverse must deliver at row `r`, column `c`. -/
def Good3 (m b e r c : ℕ) (tv : ℕ × ℕ) : Prop :=
  tv.1 < famN m b e ∧ tv.2 < m + 2 ∧ s3row m tv.1 tv.2 = r ∧ s3col m b e tv.1 tv.2 = c

lemma Hc_ge (m b i : ℕ) : m ≤ Hc m b i := by unfold Hc; omega

/-- Finish an arithmetic goal with `if`s: split, drop impossible branches, `omega`. -/
macro "close3" : tactic => `(tactic| ((try simp only [Nat.add_sub_cancel]) <;> (try split_ifs) <;>
  (try simp only [true_and, and_true]) <;> first | omega | contradiction | trivial))

/-- Every visit lies in the grid. -/
lemma s3_bounds (h : Par m b e) {t v : ℕ} (ht : t < famN m b e) (hv : v < m + 2) :
    s3row m t v < m + 2 ∧ 1 ≤ s3col m b e t v ∧ s3col m b e t v ≤ famN m b e := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  rcases task_cases ht with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2⟩ | h1
  · s3eval; refine ⟨?_, ?_, ?_⟩ <;> close3
  · s3eval; refine ⟨?_, ?_, ?_⟩ <;> close3
  · s3eval; refine ⟨?_, ?_, ?_⟩ <;> close3
  · s3eval; refine ⟨?_, ?_, ?_⟩ <;> close3
  · have a := Hc_mono m b (show t - 1 ≤ m + 1 by omega)
    have a2 := Hc_ge m b (t - 1)
    s3eval; refine ⟨?_, ?_, ?_⟩ <;> close3
  · have a := colF_bounds (m := m) hb h3 (show v ≤ m + 1 by omega)
    s3eval; refine ⟨?_, ?_, ?_⟩ <;> omega
  · s3eval; refine ⟨?_, ?_, ?_⟩ <;> close3
  · s3eval; refine ⟨?_, ?_, ?_⟩ <;> omega
  · have a := Hc_mono m b (show v ≤ m + 1 by omega)
    have a2 := Hc_ge m b v
    s3eval; refine ⟨?_, ?_, ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma s3left_ok (h : Par m b e) {r c : ℕ} (hr : r < m + 2) (hc1 : 1 ≤ c) (hcr : c ≤ r) :
    Good3 m b e r c (s3left m r c) := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  unfold s3left Good3
  split_ifs <;> (dsimp only; s3eval; refine ⟨?_, ?_, ?_, ?_⟩ <;> close3)

set_option maxHeartbeats 4000000 in
lemma s3right_ok (h : Par m b e) {r q : ℕ} (hq1 : r + 1 ≤ q) (hq : q ≤ m + 1)
    (hq0 : q = m + 1 → 1 ≤ r) : Good3 m b e r (Hc m b q) (s3right m r q) := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  unfold s3right Good3
  split_ifs with g1 g2 g3 g4 g5 g6 g7 g8
  · rw [g1]; dsimp only; rw [s3row_1, s3col_1]; close3
  · rw [g2]; dsimp only; rw [s3row_2, s3col_2]; close3
  · rw [g2]; dsimp only; rw [s3row_3, s3col_3]; close3
  · rw [g4]; dsimp only; rw [s3row_1, s3col_1]; close3
  · rw [g4]; dsimp only; rw [s3row_2, s3col_2]; close3
  · rw [g4]; dsimp only; rw [s3row_0, s3col_0]; close3
  · rw [g7]; dsimp only; rw [s3row_3, s3col_3]; close3
  · rw [g7]; dsimp only; rw [s3row_0, s3col_0]; close3
  · dsimp only; rw [s3row_ge (t := q + 1) _ (by omega), s3col_E (t := q + 1) _ (by omega) (by omega)]; close3

set_option maxHeartbeats 4000000 in
/-- **The inverse names the visit at every position.** -/
lemma s3_inv (h : Par m b e) {r c : ℕ} (hr : r < m + 2) (hc1 : 1 ≤ c) (hc : c ≤ famN m b e) :
    Good3 m b e r c (s3lab m b e r c) := by
  have F := h.facts
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := F
  have hHr := left_width (m := m) (show 1 ≤ b by omega) r
  have hHr2 := Hc_mono m b (show r ≤ m + 1 by omega)
  have hr0 : (r = 0 ∧ r * (b - 1) = 0) ∨ 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · left; subst h0; simp
    · right; exact h0
  have hnM : nMain m b = (m + 1) * (b - 1) := rfl
  have hsm : (m + 1) * (b - 1) = m * (b - 1) + (b - 1) := Nat.succ_mul m (b - 1)
  unfold s3lab
  by_cases z1 : c ≤ r
  · rw [if_pos z1]; exact s3left_ok h hr hc1 z1
  rw [if_neg z1]
  by_cases z2 : c < r + m
  · rw [if_pos z2]
    unfold Good3; dsimp only; s3eval; close3
  rw [if_neg z2]
  by_cases z3 : c < Hc m b r
  · rw [if_pos z3]
    have hl := left_bound (m := m) (b := b) (show r ≤ m + 1 by omega)
    have hcol := colF_left (m := m) (show 2 ≤ b by omega) (l := c + 1 - r - m) (r := r)
      (by omega) (by omega)
    unfold Good3; dsimp only; s3eval; close3
  rw [if_neg z3]
  by_cases z4 : c = Hc m b r
  · rw [if_pos z4]
    unfold Good3; dsimp only; s3eval; close3
  rw [if_neg z4]
  by_cases z5 : c < Hc m b (m + 1)
  · rw [if_pos z5]
    obtain ⟨q1, q2, q3, q4, q5⟩ := right_zone (show 2 ≤ b by omega) (show Hc m b r < c by omega) z5
    by_cases j0 : (c - m) % b = 0
    · rw [if_pos j0]
      have := s3right_ok h (r := r) (q := (c - m) / b) (by have := q5 j0; omega) (by omega)
        (by omega)
      rw [j0, Nat.add_zero] at q4
      rw [← q4] at this; exact this
    · rw [if_neg j0]
      have hl := left_bound (m := m) (b := b) (show (c - m) / b ≤ m + 1 by omega)
      have hq := Nat.mul_le_mul_right (b - 1) (show (c - m) / b ≤ m by omega)
      have hcol := colF_right (m := m) (show 2 ≤ b by omega) (q := (c - m) / b)
        (j := (c - m) % b) (r := r) (by omega) q3 q1
      unfold nMain at hl
      unfold Good3; dsimp only; s3eval
      (try simp only [Nat.add_sub_cancel_left])
      close3
  rw [if_neg z5]
  by_cases z6 : r = 0
  · rw [if_pos z6]
    by_cases z7 : c = famN m b e
    · rw [if_pos z7]; unfold Good3; dsimp only; s3eval; close3
    · rw [if_neg z7]; unfold Good3; dsimp only; s3eval; close3
  rw [if_neg z6]
  by_cases z8 : c = Hc m b (m + 1)
  · have hrm : r ≤ m := by
      by_contra hc'
      have hr1 : r = m + 1 := by omega
      subst hr1; exact z4 z8
    rw [if_pos z8, z8]; exact s3right_ok h (by omega) le_rfl (fun _ => by omega)
  · rw [if_neg z8]; unfold Good3; dsimp only; s3eval; close3

lemma famReq_eq (m b e a t : ℕ) (ht : t < famN m b e) :
    famReq m b e a ⟨t, ht⟩ = (if t = 0 then 2 else if t = 1 then a else if t ≤ m then famD m b e
      else if t + m < famN m b e then famN m b e
      else if t + 1 < famN m b e then famN m b e + 1 else famN m b e + b) := rfl

set_option maxHeartbeats 4000000 in
/-- **The gaps of Section 3.** -/
lemma s3_gap (h : Par m b e) {t : ℕ} (ht : t < famN m b e) {v : ℕ} (hv : v + 1 < m + 2) :
    s3P m b e t v + famReq m b e (famD m b e) ⟨t, ht⟩ ≤ s3P m b e t (v + 1) := by
  have B := (s3_bounds h ht (show v < m + 2 by omega)).2.1
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  rw [famReq_eq]
  unfold s3P
  apply slot_gap B
  rcases task_cases ht with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2⟩ | h1
  · s3eval; close3
  · s3eval; close3
  · s3eval; close3
  · s3eval; close3
  · have a := E_drop (m := m) (show 2 ≤ b by omega) (i := t - 1) (by omega)
    s3eval; close3
  · have a := colF_mono m b (t - m) v
    s3eval; close3
  · s3eval; close3
  · s3eval; close3
  · have a := Hc_succ m b v
    s3eval; close3

/-- Section 3 as visit data. -/
lemma s3_visits (h : Par m b e) :
    VisitData (m + 2) (famN m b e) (s3P m b e) (s3L m b e) (s3V m b e) := by
  have hn : 0 < famN m b e := by have := h.facts; omega
  constructor
  · intro t ht v hv
    obtain ⟨h1, h2, h3⟩ := s3_bounds h ht hv
    exact slot_lt h1 h2 h3
  · intro p hp
    have hr : p / famN m b e < m + 2 := (Nat.div_lt_iff_lt_mul hn).2 hp
    have hc := Nat.mod_lt p hn
    obtain ⟨g1, g2, g3, g4⟩ := s3_inv h hr (c := p % famN m b e + 1) (by omega) (by omega)
    refine ⟨g1, g2, ?_⟩
    unfold s3P s3L s3V
    rw [g3, g4]
    exact slot_inv

/-- The last row holds every task. -/
lemma s3_last (h : Par m b e) {t : ℕ} (ht : t < famN m b e) : s3row m t (m + 1) = m + 1 := by
  have := h.facts
  rcases Nat.lt_or_ge t 3 with h3 | h3
  · interval_cases t <;> simp only [s3row_0, s3row_1, s3row_2] <;> close3
  · exact s3row_ge _ h3

/-- The word of Section 3, reversed (so its first row is a permutation). -/
def sec3Word (m b e : ℕ) (hn : 0 < famN m b e) : ℕ → Fin (famN m b e) :=
  natWord (famN m b e) hn (revL (m + 2) (famN m b e) (s3L m b e))

/-- **Section 3 (Theorem 1, existence).** For `m ≥ 3`, `b ≥ 2`, `(m-2)b ≥ m`, `e ≤ m`, the
reversed Section 3 word is a schedule of the family whose first row contains every task. -/
theorem sec3_schedule (h : Par m b e) (hn : 0 < famN m b e) :
    IsSchedule (m + 2) (famN m b e) (famReq m b e (famD m b e)) (sec3Word m b e hn) ∧
    ∀ t : Fin (famN m b e), ∃ c < famN m b e, sec3Word m b e hn c = t := by
  have V := s3_visits h
  have R := V.rev
  refine ⟨R.schedule hn _ ?_, R.first_row hn ?_⟩
  · intro t ht
    exact rev_gap V ht (fun v hv => s3_gap h ht hv)
  · intro t ht
    refine ⟨0, by omega, ?_⟩
    obtain ⟨h1, h2, h3⟩ := s3_bounds h ht (show m + 1 < m + 2 by omega)
    have hl := s3_last h ht
    unfold revP s3P
    rw [show m + 2 - 1 - 0 = m + 1 by omega, hl]
    have : (m + 2) * famN m b e = (m + 1) * famN m b e + famN m b e := by ring
    omega

end Problem02
