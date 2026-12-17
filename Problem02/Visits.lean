/-
S.A.I.L. Problem 02, Lean build Stage 2 (Claude).
From visit lists to words.

A construction is given by three functions on natural numbers:
* `P t v`, the position of visit `v` (from 0) of task `t`;
* `L p` and `V p`, the task and the visit index found at position `p`.
`VisitData` asks that every position `P t v` lies in the word and that `(L, V)` is a
right inverse of `P` on the positions `0 .. k*n - 1`. A count of `n * k` visits and
`k * n` positions then makes `(L, V)` a bijection, so the word `natWord n hn L` has
every task exactly `k` times, at the positions `P t 0 < P t 1 < ...`.
This avoids any sorting argument: each construction only has to name, for every
position, which visit sits there.

Also here: reversal of a construction, the first row, and rounds.
-/
import Problem02.Family

namespace Problem02

open Finset

set_option linter.unusedSectionVars false

/-- A word on `Fin n` read from a label function on natural numbers. -/
def natWord (n : ℕ) (hn : 0 < n) (L : ℕ → ℕ) : ℕ → Fin n :=
  fun p => ⟨L p % n, Nat.mod_lt _ hn⟩

/-- Positions of visits, and their inverse on the word. -/
structure VisitData (k n : ℕ) (P : ℕ → ℕ → ℕ) (L V : ℕ → ℕ) : Prop where
  lt : ∀ t < n, ∀ v < k, P t v < k * n
  inv : ∀ p < k * n, L p < n ∧ V p < k ∧ P (L p) (V p) = p

variable {k n : ℕ} {P : ℕ → ℕ → ℕ} {L V : ℕ → ℕ}

/-- The inverse is two-sided: counting gives a bijection. -/
lemma VisitData.left_inv (h : VisitData k n P L V) {t v : ℕ} (ht : t < n) (hv : v < k) :
    L (P t v) = t ∧ V (P t v) = v := by
  set S := range (k * n)
  set T := range n ×ˢ range k
  have hmaps : ∀ p ∈ S, (L p, V p) ∈ T := by
    intro p hp
    have := h.inv p (mem_range.1 hp)
    simp only [T, mem_product, mem_range]
    exact ⟨this.1, this.2.1⟩
  have hinj : Set.InjOn (fun p => (L p, V p)) S := by
    intro p hp p' hp' hpp
    simp only [Prod.mk.injEq] at hpp
    have h1 := (h.inv p (mem_range.1 hp)).2.2
    have h2 := (h.inv p' (mem_range.1 hp')).2.2
    rw [← h1, ← h2, hpp.1, hpp.2]
  have himg : S.image (fun p => (L p, V p)) = T := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact hmaps p hp
    · rw [card_image_of_injOn hinj]
      simp only [S, T, card_range, card_product, Nat.mul_comm, le_refl]
  have hmem : (t, v) ∈ S.image (fun p => (L p, V p)) := by
    rw [himg]; simp only [T, mem_product, mem_range]; exact ⟨ht, hv⟩
  obtain ⟨p, hp, hpe⟩ := mem_image.1 hmem
  simp only [Prod.mk.injEq] at hpe
  have := (h.inv p (mem_range.1 hp)).2.2
  rw [hpe.1, hpe.2] at this
  rw [this]
  exact hpe

lemma natWord_val (hn : 0 < n) {p : ℕ} (hp : L p < n) : ((natWord n hn L p : Fin n) : ℕ) = L p :=
  Nat.mod_eq_of_lt hp

lemma VisitData.word_at (hn : 0 < n) (h : VisitData k n P L V) {t v : ℕ} (ht : t < n)
    (hv : v < k) : natWord n hn L (P t v) = ⟨t, ht⟩ := by
  apply Fin.ext
  rw [natWord_val hn (by rw [(h.left_inv ht hv).1]; exact ht), (h.left_inv ht hv).1]

lemma mono_of_gap {f : ℕ} {Q : ℕ → ℕ} (hg : ∀ v, v + 1 < k → Q v + f ≤ Q (v + 1)) :
    ∀ v w, v ≤ w → w < k → Q v + (w - v) * f ≤ Q w := by
  intro v w hvw hw
  induction w with
  | zero =>
    have : v = 0 := by omega
    subst this; simp
  | succ w ih =>
    rcases Nat.eq_or_lt_of_le hvw with h | h
    · subst h; simp
    · have h1 := ih (by omega) (by omega)
      have h2 := hg w hw
      have e : (w + 1 - v) * f = (w - v) * f + f := by
        rw [show w + 1 - v = (w - v) + 1 by omega, Nat.succ_mul]
      omega

/-- **Visits give a schedule.** -/
theorem VisitData.schedule (hn : 0 < n) (h : VisitData k n P L V) (f : Fin n → ℕ)
    (hgap : ∀ t (ht : t < n), ∀ v, v + 1 < k → P t v + f ⟨t, ht⟩ ≤ P t (v + 1)) :
    IsSchedule k n f (natWord n hn L) := by
  constructor
  · intro t
    have hset : (range (k * n)).filter (fun p => natWord n hn L p = t) =
        (range k).image (P t.1) := by
      ext p
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hp, hpt⟩
        obtain ⟨hL, hV, hP⟩ := h.inv p hp
        have : L p = t.1 := by rw [← natWord_val hn hL, hpt]
        refine ⟨V p, hV, ?_⟩
        rw [← this]; exact hP
      · rintro ⟨v, hv, rfl⟩
        exact ⟨h.lt t.1 t.2 v hv, h.word_at hn t.2 hv⟩
    rw [hset, card_image_of_injOn, card_range]
    intro v hv v' hv' hvv
    simp only [coe_range, Set.mem_Iio] at hv hv'
    have e1 := (h.left_inv t.2 hv).2
    have e2 := (h.left_inv t.2 hv').2
    rw [← e1, ← e2, hvv]
  · intro p q hpq hq hw
    have hp : p < k * n := by omega
    obtain ⟨hLp, hVp, hPp⟩ := h.inv p hp
    obtain ⟨hLq, hVq, hPq⟩ := h.inv q hq
    have hL : L q = L p := by
      rw [← natWord_val hn hLp, ← natWord_val hn hLq, hw]
    have hwp : natWord n hn L p = ⟨L p, hLp⟩ := Fin.ext (natWord_val hn hLp)
    rw [hwp]
    have hg := hgap (L p) hLp
    have hmono := mono_of_gap (Q := P (L p)) hg
    rw [hL] at hPq
    rcases Nat.lt_or_ge (V p) (V q) with hlt | hge
    · have h1 := hg (V p) (by omega)
      have h2 := hmono (V p + 1) (V q) hlt hVq
      omega
    · have h2 := hmono (V q) (V p) hge hVp
      omega

/-- Every task occurs in the first row. -/
theorem VisitData.first_row (hn : 0 < n) (h : VisitData k n P L V)
    (hfirst : ∀ t < n, ∃ v < k, P t v < n) : ∀ t : Fin n, ∃ c < n, natWord n hn L c = t := by
  intro t
  obtain ⟨v, hv, hP⟩ := hfirst t.1 t.2
  exact ⟨P t.1 v, hP, h.word_at hn t.2 hv⟩

/-- Every task occurs in every row. -/
theorem VisitData.round (hn : 0 < n) (h : VisitData k n P L V)
    (hrow : ∀ t < n, ∀ v < k, v * n ≤ P t v ∧ P t v < v * n + n) :
    IsRound k n (natWord n hn L) := by
  intro r hr t
  obtain ⟨h1, h2⟩ := hrow t.1 t.2 r hr
  refine ⟨P t.1 r - r * n, by omega, ?_⟩
  rw [show r * n + (P t.1 r - r * n) = P t.1 r by omega]
  exact h.word_at hn t.2 hr

/-- Reversal of a construction: position `p` becomes `k*n - 1 - p`. -/
def revP (k n : ℕ) (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun t v => k * n - 1 - P t (k - 1 - v)
def revL (k n : ℕ) (L : ℕ → ℕ) : ℕ → ℕ := fun p => L (k * n - 1 - p)
def revV (k n : ℕ) (V : ℕ → ℕ) : ℕ → ℕ := fun p => k - 1 - V (k * n - 1 - p)

lemma VisitData.rev (h : VisitData k n P L V) : VisitData k n (revP k n P) (revL k n L) (revV k n V) := by
  constructor
  · intro t ht v hv
    have := h.lt t ht (k - 1 - v) (by omega)
    simp only [revP]
    omega
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := h.inv (k * n - 1 - p) (by omega)
    refine ⟨h1, by simp only [revV]; omega, ?_⟩
    simp only [revP, revL, revV]
    rw [show k - 1 - (k - 1 - V (k * n - 1 - p)) = V (k * n - 1 - p) by omega, h3]
    omega

lemma rev_gap (h : VisitData k n P L V) {f : ℕ} {t : ℕ} (ht : t < n)
    (hg : ∀ v, v + 1 < k → P t v + f ≤ P t (v + 1)) :
    ∀ v, v + 1 < k → revP k n P t v + f ≤ revP k n P t (v + 1) := by
  intro v hv
  have h1 := hg (k - 2 - v) (by omega)
  have h2 := h.lt t ht (k - 1 - v) (by omega)
  rw [show k - 2 - v + 1 = k - 1 - v by omega] at h1
  simp only [revP]
  rw [show k - 1 - (v + 1) = k - 2 - v by omega]
  omega

lemma natWord_rev (hn : 0 < n) (p : ℕ) :
    natWord n hn (revL k n L) p = natWord n hn L (k * n - 1 - p) := rfl

/-- Positions in a grid of rows of length `n`, columns from 1. -/
lemma slot_gap {n r r' c c' x : ℕ} (hc : 1 ≤ c)
    (h : (r' = r ∧ x + c ≤ c') ∨ (r' = r + 1 ∧ x + c ≤ n + c') ∨
      (r' = r + 2 ∧ x + c ≤ 2 * n + c')) :
    r * n + c - 1 + x ≤ r' * n + c' - 1 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · omega
  · rw [Nat.succ_mul]; omega
  · have : (r + 2) * n = r * n + 2 * n := by ring
    omega

lemma slot_lt {k n r c : ℕ} (hr : r < k) (hc1 : 1 ≤ c) (hc : c ≤ n) : r * n + c - 1 < k * n := by
  have : (r + 1) * n ≤ k * n := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at this
  omega

lemma slot_inv {n p : ℕ} : (p / n) * n + (p % n + 1) - 1 = p := by
  have := Nat.div_add_mod p n
  rw [Nat.mul_comm] at this
  omega

lemma slot_row {n r c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ n) :
    r * n ≤ r * n + c - 1 ∧ r * n + c - 1 < r * n + n := by omega

end Problem02
