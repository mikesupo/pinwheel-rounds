/-
S.A.I.L. Problem 02, Lean build Stage 2 (Claude).
Theorem 1 and Corollary 2 of the manuscript in its own parameters `k` (visits) and `n`
(tasks), on the task set `Fin n`, for `k = 5, n ≥ 15` and for `k ≥ 6, n ≥ 3k - 4`.

Conversion: m = k - 2, and b, e are the quotient and remainder of n - m by m + 1, so
n = m + (m+1)b + e with 0 ≤ e ≤ m; d = n - mb + 1. The family `kReq k n a` is written
directly in k and n; `kReq_fam` shows it is the Stage 1 family `famReq m b e a`.
Both forms of schedule are covered: the gap form `IsSchedule` and the literal window
form of Definition 2, `IsWindowSchedule`; every requirement here is between 1 and kn,
where the two agree (`window_iff`). Nothing here claims that the ranges of n are minimal.
-/
import Problem02.Relaxed
import Problem02.Window

namespace Problem02

open Finset

set_option linter.unusedSectionVars false

/-- b: the quotient of n - (k - 2) by k - 1. -/
def kB (k n : ℕ) : ℕ := (n - (k - 2)) / (k - 1)

/-- The middle requirement d = n - (k - 2) b + 1. -/
def kD (k n : ℕ) : ℕ := n - (k - 2) * kB k n + 1

/-- The family of Theorem 1 on `n` tasks with `k` visits; `a` is A's requirement.
Index 0 is T, 1 is A, 2 .. k-2 the other tasks of requirement d, then the F tasks
(requirement n), the k - 3 tasks X (n + 1) and Z (n + b). -/
def kReq (k n a : ℕ) (i : Fin n) : ℕ :=
  if (i : ℕ) = 0 then 2
  else if (i : ℕ) = 1 then a
  else if (i : ℕ) ≤ k - 2 then kD k n
  else if (i : ℕ) + (k - 2) < n then n
  else if (i : ℕ) + 1 < n then n + 1
  else n + kB k n

/-- The range of Theorem 1. -/
def InRange (k n : ℕ) : Prop := (k = 5 ∧ 15 ≤ n) ∨ (6 ≤ k ∧ 3 * k - 4 ≤ n)

variable {m b e : ℕ}

lemma kB_fam (he : e ≤ m) : kB (m + 2) (famN m b e) = b := by
  unfold kB famN
  rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + (m + 1) * b + e - m = e + (m + 1) * b by omega,
    Nat.add_mul_div_left _ _ (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega), Nat.zero_add]

lemma kD_fam (he : e ≤ m) : kD (m + 2) (famN m b e) = famD m b e := by
  unfold kD
  rw [kB_fam he, show m + 2 - 2 = m by omega]
  have h1 : (m + 1) * b = m * b + b := Nat.succ_mul m b
  unfold famN famD
  omega

/-- The family in (k, n) form is the Stage 1 family. -/
lemma kReq_fam (he : e ≤ m) (a : ℕ) : kReq (m + 2) (famN m b e) a = famReq m b e a := by
  funext i
  unfold kReq famReq
  rw [kD_fam he, kB_fam he, show m + 2 - 2 = m by omega]

/-- **Parameter conversion.** In the range of Theorem 1, `k = m + 2` and `n = famN m b e`
with m = k - 2, b = (n - m) / (m + 1), e = (n - m) % (m + 1), and these satisfy the
hypotheses `Par` of the constructions. -/
lemma params_exist {k n : ℕ} (h : InRange k n) :
    ∃ m b e, k = m + 2 ∧ n = famN m b e ∧ Par m b e ∧ m = k - 2 ∧
      b = (n - (k - 2)) / (k - 1) ∧ e = (n - (k - 2)) % (k - 1) := by
  have hk : 5 ≤ k := by unfold InRange at h; omega
  have hn : 3 * k - 4 ≤ n := by unfold InRange at h; omega
  have hdm := Nat.div_add_mod (n - (k - 2)) (k - 1)
  have hmod := Nat.mod_lt (n - (k - 2)) (show 0 < k - 1 by omega)
  have hb2 : 2 ≤ (n - (k - 2)) / (k - 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  refine ⟨k - 2, (n - (k - 2)) / (k - 1), (n - (k - 2)) % (k - 1), by omega, ?_,
    ⟨by omega, hb2, ?_, by omega⟩, rfl, rfl, rfl⟩
  · unfold famN
    rw [show k - 2 + 1 = k - 1 by omega]
    omega
  · unfold InRange at h
    rcases h with ⟨rfl, hn15⟩ | ⟨hk6, -⟩
    · have hb3 : 3 ≤ (n - (5 - 2)) / (5 - 1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      norm_num at hb3 ⊢
      omega
    · have := Nat.mul_le_mul_left (k - 2 - 2) hb2
      omega

/-- Every requirement of the family is at most `k*n` once A's is. -/
lemma famReq_le (h : Par m b e) {a : ℕ} (ha : a ≤ (m + 2) * famN m b e) (i : Fin (famN m b e)) :
    famReq m b e a i ≤ (m + 2) * famN m b e := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  have h2 : 2 * famN m b e ≤ (m + 2) * famN m b e := Nat.mul_le_mul_right _ (by omega)
  unfold famReq
  split_ifs <;> omega

/-- Every requirement of the family is at least 1 once A's is. -/
lemma famReq_pos (h : Par m b e) {a : ℕ} (ha : 1 ≤ a) (i : Fin (famN m b e)) :
    1 ≤ famReq m b e a i := by
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := h.facts
  unfold famReq
  split_ifs <;> omega

/-- **Theorem 1, existence, for all sizes in the range.** The family on `n` tasks has
requirements between 1 and `kn`, a schedule whose first row contains every task, no
round schedule, and exactly `k - 1` tasks with requirement below `n`. -/
theorem theorem1 {k n : ℕ} (h : InRange k n) :
    (∀ i, 1 ≤ kReq k n (kD k n) i ∧ kReq k n (kD k n) i ≤ k * n) ∧
    (∃ w : ℕ → Fin n, IsSchedule k n (kReq k n (kD k n)) w ∧ ∀ t, ∃ c < n, w c = t) ∧
    (¬ ∃ w : ℕ → Fin n, IsSchedule k n (kReq k n (kD k n)) w ∧ IsRound k n w) ∧
    (shortSet n (kReq k n (kD k n))).card = k - 1 := by
  obtain ⟨m, b, e, rfl, rfl, hP, -, -, -⟩ := params_exist h
  obtain ⟨fN, fD, fH1, fHm, fH1', fH2, fmb, fnm, hm, hb, he⟩ := hP.facts
  have hn : 0 < famN m b e := by omega
  rw [kD_fam he, kReq_fam he]
  refine ⟨fun i => ⟨famReq_pos hP (by omega) i, famReq_le hP ?_ i⟩,
    ⟨sec3Word m b e hn, sec3_schedule hP hn⟩, family_no_round (by omega) (by omega), ?_⟩
  · have : famN m b e ≤ (m + 2) * famN m b e := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · rw [fam_short_card (by omega) (by omega) (by omega)]
    omega

/-- **Theorem 1 in the window form of Definition 2.** -/
theorem theorem1_window {k n : ℕ} (h : InRange k n) :
    (∃ w : ℕ → Fin n, IsWindowSchedule k n (kReq k n (kD k n)) w ∧ ∀ t, ∃ c < n, w c = t) ∧
    (¬ ∃ w : ℕ → Fin n, IsWindowSchedule k n (kReq k n (kD k n)) w ∧ IsRound k n w) := by
  obtain ⟨hr, ⟨w, hS, hF⟩, hno, -⟩ := theorem1 h
  have hcap : ∀ i, kReq k n (kD k n) i ≤ k * n := fun i => (hr i).2
  refine ⟨⟨w, (window_iff hcap w).2 hS, hF⟩, ?_⟩
  rintro ⟨w', hW, hR⟩
  exact hno ⟨w', (window_iff hcap w').1 hW, hR⟩

/-- **Theorem 1, lower bound, window form** (Stage 1's `counterexample_short` in the gap
form needs no cap): with requirements at most `k*n`, a task system with a schedule but no
round schedule has at least `k - 1` tasks with requirement below `n`. -/
theorem counterexample_short_window {β : Type} [Fintype β] [DecidableEq β] {k n : ℕ}
    {g : β → ℕ} (hk : 1 ≤ k) (hcap : ∀ t, g t ≤ k * n)
    (hs : ∃ w : ℕ → β, IsWindowSchedule k n g w)
    (hno : ¬ ∃ w : ℕ → β, IsWindowSchedule k n g w ∧ IsRound k n w) :
    k - 1 ≤ (shortSet n g).card := by
  obtain ⟨w, hw⟩ := hs
  refine counterexample_short hk ⟨w, (window_iff hcap w).1 hw⟩ ?_
  rintro ⟨w', hS, hR⟩
  exact hno ⟨w', (window_iff hcap w').2 hS, hR⟩

/-- **Corollary 2 for all sizes in the range**, gap form: with every other requirement
kept, a round schedule exists exactly when A's requirement is at most `d - 1`. -/
theorem corollary2_kn {k n : ℕ} (h : InRange k n) (a : ℕ) :
    (∃ w : ℕ → Fin n, IsSchedule k n (kReq k n a) w ∧ IsRound k n w) ↔ a ≤ kD k n - 1 := by
  obtain ⟨m, b, e, rfl, rfl, hP, -, -, -⟩ := params_exist h
  rw [kD_fam hP.he, kReq_fam hP.he]
  exact corollary2 hP a

/-- **Corollary 2, window form**, for every requirement `a ≤ kn` of A (the manuscript
states `1 ≤ a ≤ kn`). -/
theorem corollary2_window {k n : ℕ} (h : InRange k n) {a : ℕ} (ha : a ≤ k * n) :
    (∃ w : ℕ → Fin n, IsWindowSchedule k n (kReq k n a) w ∧ IsRound k n w) ↔
      a ≤ kD k n - 1 := by
  have hcap : ∀ i, kReq k n a i ≤ k * n := by
    obtain ⟨m, b, e, rfl, rfl, hP, -, -, -⟩ := params_exist h
    rw [kReq_fam hP.he]
    exact famReq_le hP ha
  rw [← corollary2_kn h a]
  constructor
  · rintro ⟨w, hW, hR⟩; exact ⟨w, (window_iff hcap w).1 hW, hR⟩
  · rintro ⟨w, hS, hR⟩; exact ⟨w, (window_iff hcap w).2 hS, hR⟩

end Problem02
