/-
S.A.I.L. Problem 02, Lean build Stage 2 (Claude).
Corollary 2 of the manuscript: with A's requirement lowered to d - 1 the family has a
round schedule, for every `m ≥ 3`, `b ≥ 2`, `(m-2)b ≥ m`, `0 ≤ e ≤ m`; hence a round
schedule exists exactly when A's requirement is at most d - 1.

The word (Section 4 of the manuscript). Rows from 0, columns from 1; visit `v` of every
task lies in row `v`, so every row is a permutation. The strict and main tasks keep their
Section 3 columns (X_i: i + v; Z: H_v; F main: `colF`); the F tail task u sits at N + u in
every row ("use N even in the first row"). The short tasks take slots 1 .. m + 1 in the
order B, C, E_3, ..., E_{m-1}, A, T: the task of slot `s` is at column H_s while `v < s`
and at column `s` from row `s` on. By index: T (0) has slot m + 1, A (1) slot m, and
index t with 2 ≤ t ≤ m (B, C, E_i) slot t - 1.
-/
import Problem02.Sec3Proof

namespace Problem02

set_option linter.unusedSectionVars false

section Defs

variable (m b e : ℕ)

/-- Column of visit `v` (in row `v`) of task `t`. -/
def rxcol (t v : ℕ) : ℕ :=
  if t = 0 then (if v < m + 1 then Hc m b (m + 1) else m + 1)
  else if t = 1 then (if v < m then Hc m b m else m)
  else if t ≤ m then (if v < t - 1 then Hc m b (t - 1) else t - 1)
  else if t + m < famN m b e then
    (if t - m ≤ nMain m b then colF m b (t - m) v
     else Hc m b (m + 1) + (t - m - nMain m b))
  else if t + 1 < famN m b e then t + m + 1 - famN m b e + v
  else Hc m b v

/-- Position of visit `v` of task `t`. -/
def rxP (t v : ℕ) : ℕ := v * famN m b e + rxcol m b e t v - 1

/-- The short task of slot `s` (1 ≤ s ≤ m + 1). -/
def rxt (s : ℕ) : ℕ := if s = m + 1 then 0 else if s = m then 1 else s + 1

/-- The task in row `r`, column `c` (its visit index is `r`). -/
def rxlab (r c : ℕ) : ℕ :=
  if c ≤ r then rxt m c
  else if c < r + m then c + famN m b e - m - 1 - r
  else if c < Hc m b r then c + 1 - r
  else if c = Hc m b r then famN m b e - 1
  else if c < Hc m b (m + 1) then
    (if (c - m) % b = 0 then rxt m ((c - m) / b)
     else m + ((c - m) / b * (b - 1) + (c - m) % b))
  else if c = Hc m b (m + 1) then 0
  else c + m + nMain m b - Hc m b (m + 1)

/-- Task at position `p`. -/
def rxL (p : ℕ) : ℕ := rxlab m b e (p / famN m b e) (p % famN m b e + 1)
/-- Visit index at position `p` (its row). -/
def rxV (p : ℕ) : ℕ := p / famN m b e

end Defs

variable {m b e : ℕ}

lemma rxcol_0 (v : ℕ) : rxcol m b e 0 v = (if v < m + 1 then Hc m b (m + 1) else m + 1) := rfl
lemma rxcol_1 (v : ℕ) : rxcol m b e 1 v = (if v < m then Hc m b m else m) := rfl

lemma rxcol_S {t : ℕ} (v : ℕ) (h1 : 2 ≤ t) (h2 : t ≤ m) :
    rxcol m b e t v = (if v < t - 1 then Hc m b (t - 1) else t - 1) := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  simp only [rxcol, a0, a1, h2, if_false, if_true]

lemma rxcol_Fm {t : ℕ} (v : ℕ) (hm : 1 ≤ m) (h1 : m < t) (h2 : t + m < famN m b e)
    (h3 : t - m ≤ nMain m b) : rxcol m b e t v = colF m b (t - m) v := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a4 : ¬ t ≤ m := by omega
  simp only [rxcol, a0, a1, a4, h2, h3, if_false, if_true]

lemma rxcol_Ft {t : ℕ} (v : ℕ) (hm : 1 ≤ m) (h1 : m < t) (h2 : t + m < famN m b e)
    (h3 : nMain m b < t - m) :
    rxcol m b e t v = Hc m b (m + 1) + (t - m - nMain m b) := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a4 : ¬ t ≤ m := by omega
  have a5 : ¬ t - m ≤ nMain m b := by omega
  simp only [rxcol, a0, a1, a4, a5, h2, if_false, if_true]

lemma rxcol_X {t : ℕ} (v : ℕ) (h0 : m < t) (h1 : famN m b e ≤ t + m)
    (h2 : t + 1 < famN m b e) : rxcol m b e t v = t + m + 1 - famN m b e + v := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a4 : ¬ t ≤ m := by omega
  have a5 : ¬ t + m < famN m b e := by omega
  simp only [rxcol, a0, a1, a4, a5, h2, if_false, if_true]

lemma rxcol_Z {t : ℕ} (v : ℕ) (hm : 1 ≤ m) (h0 : m < t) (h1 : t + 1 = famN m b e) :
    rxcol m b e t v = Hc m b v := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a4 : ¬ t ≤ m := by omega
  have a5 : ¬ t + m < famN m b e := by omega
  have a6 : ¬ t + 1 < famN m b e := by omega
  simp only [rxcol, a0, a1, a4, a5, a6, if_false]

/-- Rewrite the columns of the relaxed word; side conditions by `omega`. -/
macro "rxeval" : tactic => `(tactic| simp (disch := omega) only [rxcol_0, rxcol_1, rxcol_S,
  rxcol_Fm, rxcol_Ft, rxcol_X, rxcol_Z])

/-- The classes of task indices for the relaxed word. -/
lemma rx_cases {t : ℕ} (ht : t < famN m b e) :
    t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t ≤ m) ∨
    (m < t ∧ t + m < famN m b e ∧ t - m ≤ nMain m b) ∨
    (m < t ∧ t + m < famN m b e ∧ nMain m b < t - m) ∨
    (m < t ∧ famN m b e ≤ t + m ∧ t + 1 < famN m b e) ∨ (m < t ∧ t + 1 = famN m b e) := by
  omega

/-- The short task of slot `s` sits at column `H_s` before row `s` and at `s` from then on. -/
lemma rx_short (h : Par m b e) {s : ℕ} (r : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ m + 1) :
    rxt m s < famN m b e ∧ rxcol m b e (rxt m s) r = (if r < s then Hc m b s else s) := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  rcases (show s = m + 1 ∨ s = m ∨ s + 1 ≤ m by omega) with g | g | g
  · subst s
    have e1 : rxt m (m + 1) = 0 := by simp [rxt]
    rw [e1]; exact ⟨by omega, rxcol_0 r⟩
  · subst s
    have e1 : rxt m m = 1 := by unfold rxt; rw [if_neg (by omega), if_pos rfl]
    rw [e1]; exact ⟨by omega, rxcol_1 r⟩
  · have e1 : rxt m s = s + 1 := by unfold rxt; rw [if_neg (by omega), if_neg (by omega)]
    rw [e1, rxcol_S r (by omega) (by omega), Nat.add_sub_cancel]
    exact ⟨by omega, rfl⟩

/-- Every visit lies in the grid. -/
lemma rx_bounds (h : Par m b e) {t v : ℕ} (ht : t < famN m b e) (hv : v < m + 2) :
    1 ≤ rxcol m b e t v ∧ rxcol m b e t v ≤ famN m b e := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  rcases rx_cases ht with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
  · rw [rxcol_0]; constructor <;> close3
  · rw [rxcol_1]; constructor <;> close3
  · have a := Hc_mono m b (show t - 1 ≤ m + 1 by omega)
    have a2 := Hc_ge m b (t - 1)
    rw [rxcol_S v h1 h2]; constructor <;> close3
  · have a := colF_bounds (m := m) hb h3 (show v ≤ m + 1 by omega)
    rw [rxcol_Fm v (by omega) h1 h2 h3]; constructor <;> omega
  · rw [rxcol_Ft v (by omega) h1 h2 h3]; constructor <;> omega
  · rw [rxcol_X v h0 h1 h2]; constructor <;> omega
  · have a := Hc_mono m b (show v ≤ m + 1 by omega)
    have a2 := Hc_ge m b v
    rw [rxcol_Z v (by omega) h0 h1]; constructor <;> omega

set_option maxHeartbeats 4000000 in
/-- **The inverse names the task at every position of row `r`.** -/
lemma rx_inv (h : Par m b e) {r c : ℕ} (hr : r < m + 2) (hc1 : 1 ≤ c) (hc : c ≤ famN m b e) :
    rxlab m b e r c < famN m b e ∧ rxcol m b e (rxlab m b e r c) r = c := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  have hHr := left_width (m := m) (show 1 ≤ b by omega) r
  have hHr2 := Hc_mono m b (show r ≤ m + 1 by omega)
  have hr0 : (r = 0 ∧ r * (b - 1) = 0) ∨ 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · left; subst h0; simp
    · right; exact h0
  have hnM : nMain m b = (m + 1) * (b - 1) := rfl
  have hsm : (m + 1) * (b - 1) = m * (b - 1) + (b - 1) := Nat.succ_mul m (b - 1)
  unfold rxlab
  by_cases z1 : c ≤ r
  · rw [if_pos z1]
    obtain ⟨a1, a2⟩ := rx_short h r hc1 (show c ≤ m + 1 by omega)
    rw [a2, if_neg (show ¬ r < c by omega)]
    exact ⟨a1, rfl⟩
  rw [if_neg z1]
  by_cases z2 : c < r + m
  · rw [if_pos z2]; rxeval; close3
  rw [if_neg z2]
  by_cases z3 : c < Hc m b r
  · rw [if_pos z3]
    have hl := left_bound (m := m) (b := b) (show r ≤ m + 1 by omega)
    have hcol := colF_left (m := m) (show 2 ≤ b by omega) (l := c + 1 - r - m) (r := r)
      (by omega) (by omega)
    rxeval; close3
  rw [if_neg z3]
  by_cases z4 : c = Hc m b r
  · rw [if_pos z4]; rxeval; close3
  rw [if_neg z4]
  by_cases z5 : c < Hc m b (m + 1)
  · rw [if_pos z5]
    obtain ⟨q1, q2, q3, q4, q5⟩ := right_zone (show 2 ≤ b by omega) (show Hc m b r < c by omega) z5
    by_cases j0 : (c - m) % b = 0
    · rw [if_pos j0]
      have hq := q5 j0
      obtain ⟨a1, a2⟩ := rx_short h r (s := (c - m) / b) (by omega) (by omega)
      rw [a2, if_pos hq]
      rw [j0, Nat.add_zero] at q4
      exact ⟨a1, q4.symm⟩
    · rw [if_neg j0]
      have hl := left_bound (m := m) (b := b) (show (c - m) / b ≤ m + 1 by omega)
      have hq := Nat.mul_le_mul_right (b - 1) (show (c - m) / b ≤ m by omega)
      have hcol := colF_right (m := m) (show 2 ≤ b by omega) (q := (c - m) / b)
        (j := (c - m) % b) (r := r) (by omega) q3 q1
      unfold nMain at hl
      rxeval
      (try simp only [Nat.add_sub_cancel_left])
      close3
  rw [if_neg z5]
  by_cases z6 : c = Hc m b (m + 1)
  · rw [if_pos z6]
    have hrm : r < m + 1 := by
      by_contra hc'
      have hr1 : r = m + 1 := by omega
      subst hr1; exact z4 z6
    rw [rxcol_0, if_pos hrm]
    exact ⟨by omega, z6.symm⟩
  · rw [if_neg z6]; rxeval; close3

set_option maxHeartbeats 4000000 in
/-- **The gaps of the relaxed word**, with A's requirement `d - 1`. -/
lemma rx_gap (h : Par m b e) {t : ℕ} (ht : t < famN m b e) {v : ℕ} (hv : v + 1 < m + 2) :
    rxP m b e t v + famReq m b e (famD m b e - 1) ⟨t, ht⟩ ≤ rxP m b e t (v + 1) := by
  have B := (rx_bounds h ht (show v < m + 2 by omega)).1
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  rw [famReq_eq]
  unfold rxP
  apply slot_gap B
  right; left
  refine ⟨rfl, ?_⟩
  rcases rx_cases ht with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
  · rw [rxcol_0, rxcol_0]; close3
  · rw [rxcol_1, rxcol_1]; close3
  · have a := E_drop (m := m) (show 2 ≤ b by omega) (i := t - 1) (by omega)
    rw [rxcol_S v h1 h2, rxcol_S (v + 1) h1 h2]; close3
  · have a := colF_mono m b (t - m) v
    rw [rxcol_Fm v (by omega) h1 h2 h3, rxcol_Fm (v + 1) (by omega) h1 h2 h3]; close3
  · rw [rxcol_Ft v (by omega) h1 h2 h3, rxcol_Ft (v + 1) (by omega) h1 h2 h3]; close3
  · rw [rxcol_X v h0 h1 h2, rxcol_X (v + 1) h0 h1 h2]; close3
  · have a := Hc_succ m b v
    rw [rxcol_Z v (by omega) h0 h1, rxcol_Z (v + 1) (by omega) h0 h1]; close3

/-- The relaxed word as visit data. -/
lemma rx_visits (h : Par m b e) :
    VisitData (m + 2) (famN m b e) (rxP m b e) (rxL m b e) (rxV m b e) := by
  have hn : 0 < famN m b e := by have := h.facts; omega
  constructor
  · intro t ht v hv
    obtain ⟨h1, h2⟩ := rx_bounds h ht hv
    exact slot_lt hv h1 h2
  · intro p hp
    have hr : p / famN m b e < m + 2 := (Nat.div_lt_iff_lt_mul hn).2 hp
    have hc := Nat.mod_lt p hn
    obtain ⟨g1, g2⟩ := rx_inv h hr (c := p % famN m b e + 1) (by omega) (by omega)
    refine ⟨g1, hr, ?_⟩
    unfold rxP rxL rxV
    rw [g2]
    exact slot_inv

/-- The relaxed word of Corollary 2. -/
def rxWord (m b e : ℕ) (hn : 0 < famN m b e) : ℕ → Fin (famN m b e) :=
  natWord (famN m b e) hn (rxL m b e)

/-- **Corollary 2, construction.** The relaxed word is a round schedule of the family once
A's requirement is `d - 1`. -/
theorem relaxed_round (h : Par m b e) (hn : 0 < famN m b e) :
    IsSchedule (m + 2) (famN m b e) (famReq m b e (famD m b e - 1)) (rxWord m b e hn) ∧
    IsRound (m + 2) (famN m b e) (rxWord m b e hn) := by
  have V := rx_visits h
  refine ⟨V.schedule hn _ (fun t ht v hv => rx_gap h ht hv), V.round hn ?_⟩
  intro t ht v hv
  obtain ⟨h1, h2⟩ := rx_bounds h ht hv
  unfold rxP
  exact slot_row h1 h2

/-- **Corollary 2 (exact threshold).** For every requirement `a` of A, the family has a
round schedule exactly when `a ≤ d - 1`. -/
theorem corollary2 (h : Par m b e) (a : ℕ) :
    (∃ w : ℕ → Fin (famN m b e), IsSchedule (m + 2) (famN m b e) (famReq m b e a) w ∧
      IsRound (m + 2) (famN m b e) w) ↔ a ≤ famD m b e - 1 := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  have hn : 0 < famN m b e := by omega
  constructor
  · intro hex
    by_contra hlt
    exact family_no_round_ge (e := e) (show 1 ≤ m by omega) (show 1 ≤ b by omega)
      (a := a) (by omega) hex
  · intro ha
    obtain ⟨S, R⟩ := relaxed_round h hn
    refine ⟨rxWord m b e hn, S.mono ?_, R⟩
    intro i
    unfold famReq
    split_ifs <;> omega

end Problem02
