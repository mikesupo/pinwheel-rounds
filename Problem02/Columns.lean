/-
S.A.I.L. Problem 02, Lean build Stage 2 (Claude).
Columns shared by both constructions, and the arithmetic of the parameters.

Columns are numbered from 1 (as in the manuscript), rows from 0.
* `Hc m b i = m + i*b` is the manuscript's `H_i`; `N = H_(m+1)`.
* There are `nMain m b = (m+1)(b-1)` main tasks of requirement `n`; main task `l`
  (`1 ≤ l ≤ nMain`) lies in block `hF b l = (l-1)/(b-1)` and in row `v` at column
  `colF m b l v = m + l + max (hF b l) (v-1)`. This is Astra's direct formula
  `H_h + j + (v - h - 1)` with `l = h(b-1) + j`, `1 ≤ j < b`, written through `l`.
-/
import Problem02.Visits

namespace Problem02

set_option linter.unusedSectionVars false

/-- The manuscript's `H_i`. -/
def Hc (m b i : ℕ) : ℕ := m + i * b

/-- Number of main tasks of requirement `n`. -/
def nMain (m b : ℕ) : ℕ := (m + 1) * (b - 1)

/-- Block of main task `l`. -/
def hF (b l : ℕ) : ℕ := (l - 1) / (b - 1)

/-- Column of main task `l` in row `v`. -/
def colF (m b l v : ℕ) : ℕ := m + l + max (hF b l) (v - 1)

/-- The parameter range of Section 3: `m ≥ 3`, `b ≥ 2`, `(m-2)b ≥ m`, `e ≤ m`. -/
structure Par (m b e : ℕ) : Prop where
  hm : 3 ≤ m
  hb : 2 ≤ b
  hmb : m ≤ (m - 2) * b
  he : e ≤ m

variable {m b e : ℕ}

/-- The linear facts used everywhere, with `m*b` as the only product. -/
lemma Par.facts (h : Par m b e) :
    famN m b e = m + m * b + b + e ∧ famD m b e = m + b + e + 1 ∧
    Hc m b (m + 1) = m + m * b + b ∧ Hc m b m = m + m * b ∧ Hc m b 1 = m + b ∧
    Hc m b 2 = m + 2 * b ∧ m + 2 * b ≤ m * b ∧ nMain m b + m + 1 = m * b + b ∧
    3 ≤ m ∧ 2 ≤ b ∧ e ≤ m := by
  obtain ⟨hm, hb, hmb, he⟩ := h
  have h1 : (m + 1) * b = m * b + b := Nat.succ_mul m b
  have h2 : (m - 2) * b + 2 * b = m * b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h3 : (m + 1) * (b - 1) + (m + 1) = (m + 1) * b := by
    rw [← Nat.mul_succ]; congr 1; omega
  refine ⟨?_, rfl, ?_, rfl, ?_, rfl, ?_, ?_, hm, hb, he⟩
  · unfold famN; omega
  · unfold Hc; omega
  · unfold Hc; omega
  · omega
  · unfold nMain; omega

lemma Hc_succ (m b v : ℕ) : Hc m b (v + 1) = Hc m b v + b := by
  unfold Hc; rw [Nat.succ_mul]; omega

lemma Hc_mono (m b : ℕ) {v w : ℕ} (h : v ≤ w) : Hc m b v ≤ Hc m b w := by
  unfold Hc; have := Nat.mul_le_mul_right b h; omega

lemma Hc_lt (m : ℕ) {b v w : ℕ} (h : v < w) : Hc m b v + b ≤ Hc m b w := by
  rw [← Hc_succ]; exact Hc_mono m b h

/-- A drop from `H_i` to `i` with `1 ≤ i ≤ m - 1` is at most `mb - 1`. -/
lemma E_drop (hb : 2 ≤ b) {i : ℕ} (him : i + 1 ≤ m) : Hc m b i + 1 ≤ m * b + i := by
  unfold Hc
  have h1 : i * b + (m - i) * b = m * b := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
  have h2 : (m - i) * 2 ≤ (m - i) * b := Nat.mul_le_mul_left _ hb
  omega

lemma hF_eq (hb : 2 ≤ b) {q j : ℕ} (hj1 : 1 ≤ j) (hj : j < b) : hF b (q * (b - 1) + j) = q := by
  unfold hF
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

lemma hF_lt (hb : 2 ≤ b) {l r : ℕ} (hl : l ≤ r * (b - 1)) (hl1 : 1 ≤ l) : hF b l < r := by
  unfold hF
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

lemma hF_le (hb : 2 ≤ b) {l : ℕ} (hl : l ≤ nMain m b) : hF b l ≤ m := by
  have : hF b l < m + 1 := by
    unfold hF
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hpos : 1 ≤ (m + 1) * (b - 1) := Nat.mul_pos (by omega) (by omega)
    unfold nMain at hl
    omega
  omega

lemma colF_mono (m b l v : ℕ) : colF m b l v ≤ colF m b l (v + 1) := by
  unfold colF; omega

lemma colF_bounds (hb : 2 ≤ b) {l v : ℕ} (hl : l ≤ nMain m b) (hv : v ≤ m + 1) :
    m ≤ colF m b l v ∧ colF m b l v ≤ m + nMain m b + m := by
  have := hF_le (m := m) hb hl
  unfold colF; omega

/-- Main task in the left part of row `r` (between the `X` tasks and `Z`). -/
lemma colF_left (hb : 2 ≤ b) {l r : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ r * (b - 1)) :
    colF m b l r = m + l + (r - 1) := by
  have := hF_lt hb hl hl1
  unfold colF; omega

/-- Main task in block `q ≥ r`, right of `Z`. -/
lemma colF_right (hb : 2 ≤ b) {q j r : ℕ} (hj1 : 1 ≤ j) (hj : j < b) (hrq : r ≤ q) :
    colF m b (q * (b - 1) + j) r = Hc m b q + j := by
  unfold colF Hc
  rw [hF_eq hb hj1 hj]
  have h1 : q * (b - 1) = q * b - q := Nat.mul_sub_one q b
  have h2 : q ≤ q * b := Nat.le_mul_of_pos_right q (by omega)
  omega

/-- A column strictly between `H_r` and `N` is some `H_q + j` with `r ≤ q ≤ m`, `j < b`. -/
lemma right_zone (hb : 2 ≤ b) {r c : ℕ} (h1 : Hc m b r < c) (h2 : c < Hc m b (m + 1)) :
    r ≤ (c - m) / b ∧ (c - m) / b ≤ m ∧ (c - m) % b < b ∧
      c = Hc m b ((c - m) / b) + (c - m) % b ∧ ((c - m) % b = 0 → r < (c - m) / b) := by
  have hd := Nat.div_add_mod (c - m) b
  have hj := Nat.mod_lt (c - m) (show 0 < b by omega)
  set q := (c - m) / b
  set j := (c - m) % b
  unfold Hc at h1 h2 ⊢
  have hq : b * q = q * b := Nat.mul_comm b q
  have e1 : c = m + q * b + j := by omega
  refine ⟨?_, ?_, hj, e1, ?_⟩
  · by_contra hc
    have := Nat.mul_le_mul_right b (show q + 1 ≤ r by omega)
    rw [Nat.succ_mul] at this
    omega
  · by_contra hc
    have := Nat.mul_le_mul_right b (show m + 1 ≤ q by omega)
    omega
  · intro hj0
    by_contra hc
    have := Nat.mul_le_mul_right b (show q ≤ r by omega)
    omega

/-- Bounds for `H_v` with `v ≤ m + 1`. -/
lemma Hc_le_N {v : ℕ} (hv : v ≤ m + 1) : Hc m b v ≤ Hc m b (m + 1) := Hc_mono m b hv

lemma left_bound {r : ℕ} (hr : r ≤ m + 1) : r * (b - 1) ≤ nMain m b := by
  unfold nMain; exact Nat.mul_le_mul_right _ hr

lemma left_width (hb : 1 ≤ b) (r : ℕ) : Hc m b r = m + r * (b - 1) + r := by
  unfold Hc
  have h1 : r * (b - 1) = r * b - r := Nat.mul_sub_one r b
  have h2 : r ≤ r * b := Nat.le_mul_of_pos_right r hb
  omega

end Problem02
