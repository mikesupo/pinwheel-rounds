/-
S.A.I.L. Problem 02, Lean build Stage 2 (Claude).
Section 3 of the manuscript: a schedule whose last row is a permutation, for every
`m ≥ 3`, `b ≥ 2`, `(m-2)b ≥ m`, `0 ≤ e ≤ m`; reversed, a schedule whose first row is
a permutation.

Task indices as in `famReq`: T = 0, A = 1, B = 2, C = 3, E_i = i + 1 (3 ≤ i ≤ m-1),
F_l = m + l (main for l ≤ nMain, then the e tail tasks), X_i = n - m - 1 + i, Z = n - 1.
Rows from 0 (the manuscript's row r is row r - 1 here), columns from 1.

`s3row t v`, `s3col t v`: where visit `v` of task `t` is.
* X_i: column i + v.   Z: column H_v.   E_i: H_i while v < i, then i.
* F main: `colF`.   F tail u: N + u - 1 in row 0, N + u later.
* T, A, B, C: the table of Section 3 (with the visits of A, B, T that share or skip
  a row).
`s3lab r c`: which visit sits in row `r`, column `c` (the inverse).
-/
import Problem02.Columns
import Mathlib.Tactic.IntervalCases

namespace Problem02

set_option linter.unusedSectionVars false

section Defs

variable (m b e : ℕ)

/-- Row of visit `v` of task `t`. -/
def s3row (t v : ℕ) : ℕ :=
  if t = 0 then (if v ≤ m - 2 then v + 1 else if v = m + 1 then m + 1 else m)
  else if t = 1 then (if v ≤ 1 then 0 else if v ≤ m - 1 then v - 1 else v)
  else if t = 2 then (if v = m then m - 1 else v)
  else v

/-- Column of visit `v` of task `t`. -/
def s3col (t v : ℕ) : ℕ :=
  if t = 0 then (if v ≤ m - 2 then Hc m b m else if v = m then Hc m b (m + 1) else m)
  else if t = 1 then (if v = 0 then Hc m b 1 else if v = 1 then famN m b e
      else if v ≤ m - 1 then Hc m b (m + 1) else if v = m then 2 else m + 1)
  else if t = 2 then (if v = 0 then Hc m b 2 else if v ≤ m - 1 then 1
      else if v = m then Hc m b (m + 1) else 2)
  else if t = 3 then (if v = 0 then Hc m b m else if v = 1 then Hc m b 2
      else if v ≤ m - 1 then 2 else 1)
  else if t ≤ m then (if v < t - 1 then Hc m b (t - 1) else t - 1)
  else if t + m < famN m b e then
    (if t - m ≤ nMain m b then colF m b (t - m) v
     else if v = 0 then Hc m b (m + 1) + (t - m - nMain m b) - 1
     else Hc m b (m + 1) + (t - m - nMain m b))
  else if t + 1 < famN m b e then t + m + 1 - famN m b e + v
  else Hc m b v

/-- Position of visit `v` of task `t`. -/
def s3P (t v : ℕ) : ℕ := s3row m t v * famN m b e + s3col m b e t v - 1

/-- Left short slot `c ≤ r` of row `r`. -/
def s3left (r c : ℕ) : ℕ × ℕ :=
  if c = 1 then (if r ≤ m - 1 then (2, r) else (3, r))
  else if c = 2 then (if r ≤ m - 1 then (3, r) else if r = m then (1, m) else (2, m + 1))
  else if c = m + 1 then (1, m + 1)
  else if c = m then (0, if r = m then m - 1 else m + 1)
  else (c + 1, r)

/-- Right short slot `H_q` (`q > r`) of row `r`; `q = m + 1` means column `N`. -/
def s3right (r q : ℕ) : ℕ × ℕ :=
  if q = 1 then (1, 0)
  else if q = 2 then (if r = 0 then (2, 0) else (3, 1))
  else if q = m + 1 then (if r ≤ m - 2 then (1, r + 1) else if r = m - 1 then (2, m) else (0, m))
  else if q = m then (if r = 0 then (3, 0) else (0, r - 1))
  else (q + 1, r)

/-- The visit (task, index) in row `r`, column `c`. -/
def s3lab (r c : ℕ) : ℕ × ℕ :=
  if c ≤ r then s3left m r c
  else if c < r + m then (c + famN m b e - m - 1 - r, r)
  else if c < Hc m b r then (c + 1 - r, r)
  else if c = Hc m b r then (famN m b e - 1, r)
  else if c < Hc m b (m + 1) then
    (if (c - m) % b = 0 then s3right m r ((c - m) / b)
     else (m + ((c - m) / b * (b - 1) + (c - m) % b), r))
  else if r = 0 then
    (if c = famN m b e then (1, 1) else (c + 1 + m + nMain m b - Hc m b (m + 1), 0))
  else if c = Hc m b (m + 1) then s3right m r (m + 1)
  else (c + m + nMain m b - Hc m b (m + 1), r)

/-- Task at position `p`. -/
def s3L (p : ℕ) : ℕ := (s3lab m b e (p / famN m b e) (p % famN m b e + 1)).1
/-- Visit index at position `p`. -/
def s3V (p : ℕ) : ℕ := (s3lab m b e (p / famN m b e) (p % famN m b e + 1)).2

end Defs

variable {m b e : ℕ}

/-! Rows and columns by class of task (rewrite rules with arithmetic side conditions). -/

lemma s3row_0 (v : ℕ) : s3row m 0 v = (if v ≤ m - 2 then v + 1 else if v = m + 1 then m + 1 else m) := rfl
lemma s3row_1 (v : ℕ) : s3row m 1 v = (if v ≤ 1 then 0 else if v ≤ m - 1 then v - 1 else v) := rfl
lemma s3row_2 (v : ℕ) : s3row m 2 v = (if v = m then m - 1 else v) := rfl
lemma s3row_3 (v : ℕ) : s3row m 3 v = v := rfl
lemma s3row_ge {t : ℕ} (v : ℕ) (h : 3 ≤ t) : s3row m t v = v := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a2 : t ≠ 2 := by omega
  simp only [s3row, a0, a1, a2, if_false]

lemma s3col_0 (v : ℕ) : s3col m b e 0 v =
    (if v ≤ m - 2 then Hc m b m else if v = m then Hc m b (m + 1) else m) := rfl
lemma s3col_1 (v : ℕ) : s3col m b e 1 v = (if v = 0 then Hc m b 1 else if v = 1 then famN m b e
    else if v ≤ m - 1 then Hc m b (m + 1) else if v = m then 2 else m + 1) := rfl
lemma s3col_2 (v : ℕ) : s3col m b e 2 v = (if v = 0 then Hc m b 2 else if v ≤ m - 1 then 1
    else if v = m then Hc m b (m + 1) else 2) := rfl
lemma s3col_3 (v : ℕ) : s3col m b e 3 v = (if v = 0 then Hc m b m else if v = 1 then Hc m b 2
    else if v ≤ m - 1 then 2 else 1) := rfl

lemma s3col_E {t : ℕ} (v : ℕ) (h1 : 4 ≤ t) (h2 : t ≤ m) :
    s3col m b e t v = (if v < t - 1 then Hc m b (t - 1) else t - 1) := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a2 : t ≠ 2 := by omega
  have a3 : t ≠ 3 := by omega
  simp only [s3col, a0, a1, a2, a3, h2, if_false, if_true]

lemma s3col_Fm {t : ℕ} (v : ℕ) (hm : 3 ≤ m) (h1 : m < t) (h2 : t + m < famN m b e)
    (h3 : t - m ≤ nMain m b) : s3col m b e t v = colF m b (t - m) v := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a2 : t ≠ 2 := by omega
  have a3 : t ≠ 3 := by omega
  have a4 : ¬ t ≤ m := by omega
  simp only [s3col, a0, a1, a2, a3, a4, h2, h3, if_false, if_true]

lemma s3col_Ft {t : ℕ} (v : ℕ) (hm : 3 ≤ m) (h1 : m < t) (h2 : t + m < famN m b e)
    (h3 : nMain m b < t - m) : s3col m b e t v =
    (if v = 0 then Hc m b (m + 1) + (t - m - nMain m b) - 1
      else Hc m b (m + 1) + (t - m - nMain m b)) := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a2 : t ≠ 2 := by omega
  have a3 : t ≠ 3 := by omega
  have a4 : ¬ t ≤ m := by omega
  have a5 : ¬ t - m ≤ nMain m b := by omega
  simp only [s3col, a0, a1, a2, a3, a4, a5, h2, if_false, if_true]

lemma s3col_X {t : ℕ} (v : ℕ) (hm : 3 ≤ m) (h0 : m < t) (h1 : famN m b e ≤ t + m)
    (h2 : t + 1 < famN m b e) : s3col m b e t v = t + m + 1 - famN m b e + v := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a2 : t ≠ 2 := by omega
  have a3 : t ≠ 3 := by omega
  have a4 : ¬ t ≤ m := by omega
  have a5 : ¬ t + m < famN m b e := by omega
  simp only [s3col, a0, a1, a2, a3, a4, a5, h2, if_false, if_true]

lemma s3col_Z {t : ℕ} (v : ℕ) (hm : 3 ≤ m) (h0 : m < t) (h1 : t + 1 = famN m b e) :
    s3col m b e t v = Hc m b v := by
  have a0 : t ≠ 0 := by omega
  have a1 : t ≠ 1 := by omega
  have a2 : t ≠ 2 := by omega
  have a3 : t ≠ 3 := by omega
  have a4 : ¬ t ≤ m := by omega
  have a5 : ¬ t + m < famN m b e := by omega
  have a6 : ¬ t + 1 < famN m b e := by omega
  simp only [s3col, a0, a1, a2, a3, a4, a5, a6, if_false]

/-- Rewrite rows and columns of the Section 3 visits; side conditions by `omega`. -/
macro "s3eval" : tactic => `(tactic| simp (disch := omega) only [s3row_0, s3row_1, s3row_2, s3row_3,
  s3row_ge, s3col_0, s3col_1, s3col_2, s3col_3, s3col_E, s3col_Fm, s3col_Ft, s3col_X, s3col_Z])

/-- The classes of task indices. -/
lemma task_cases {t : ℕ} (ht : t < famN m b e) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ (4 ≤ t ∧ t ≤ m) ∨
    (m < t ∧ t + m < famN m b e ∧ t - m ≤ nMain m b) ∨
    (m < t ∧ t + m < famN m b e ∧ nMain m b < t - m) ∨
    (famN m b e ≤ t + m ∧ t + 1 < famN m b e) ∨ t + 1 = famN m b e := by
  omega

end Problem02
