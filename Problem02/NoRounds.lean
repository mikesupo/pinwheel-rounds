/-
S.A.I.L. Problem 02, Lean build Stage 1 (Claude).
Section 2 of the manuscript in the round model, for every k and n.

Hypotheses of the main theorem `no_round_pos`: `n` tasks; at most `k - 1` short
tasks (requirement `< n`); `s` strict tasks (requirement `> n`) with `s + 2 ≤ k`;
one strict task `z` with requirement at least `n + b`; and every short task other
than one task `T` satisfies `n < f t + s*b`. Then no round schedule exists.

Route (positions in a round schedule; rows and columns from 0):
* `sc_cross`: short tasks before column `c` gain exactly the long tasks that cross `c`.
* `strict_row`: a strict task has exactly `r` short tasks before it in row `r`;
  hence no short task lies in its path (`no_short_old`, `no_short_new`), and no other
  long task crosses its new column (`cross_one`).
* `order_step`, `interleave`: strict tasks keep their order, and each one reaches at most
  the old column of the next.
* `chain`: after `i` rows a strict task is at most at the old column of a strict task
  `i` places later.
* `mover`: at each transition a short task moves from the right of all strict tasks to
  their left; at transitions `j` and `j+1` (`j` the rank of `z`) it must be `T`.
-/
import Problem02.Word
import Mathlib.Data.Finset.Max

namespace Problem02

open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {k n : ℕ} {f : α → ℕ} {pos : ℕ → α → ℕ}

/-- Tasks in row `r` before column `c`. -/
def belowSet (pos : ℕ → α → ℕ) (r c : ℕ) : Finset α := univ.filter (fun t => pos r t < c)

/-- Number of short tasks in row `r` before column `c`. -/
def scount (n : ℕ) (f : α → ℕ) (pos : ℕ → α → ℕ) (r c : ℕ) : ℕ :=
  ((belowSet pos r c).filter (fun t => f t < n)).card

/-- Number of long tasks in row `r` before column `c`. -/
def lcount (n : ℕ) (f : α → ℕ) (pos : ℕ → α → ℕ) (r c : ℕ) : ℕ :=
  ((belowSet pos r c).filter (fun t => ¬ f t < n)).card

/-- Long tasks before column `c` in row `r` and at column `c` or later in row `r + 1`. -/
def crossSet (n : ℕ) (f : α → ℕ) (pos : ℕ → α → ℕ) (r c : ℕ) : Finset α :=
  ((belowSet pos r c).filter (fun t => ¬ f t < n)).filter (fun t => ¬ pos (r + 1) t < c)

/-- Short tasks of row `r` in columns `c ≤ col < c'`. -/
def shortBetween (n : ℕ) (f : α → ℕ) (pos : ℕ → α → ℕ) (r c c' : ℕ) : Finset α :=
  ((belowSet pos r c').filter (fun t => f t < n)).filter (fun t => ¬ pos r t < c)

/-- Strict tasks `u` with `pos 0 x ≤ pos 0 u < pos 0 y`. -/
def between0 (n : ℕ) (f : α → ℕ) (pos : ℕ → α → ℕ) (x y : α) : Finset α :=
  (strictSet n f).filter (fun u => pos 0 x ≤ pos 0 u ∧ pos 0 u < pos 0 y)

lemma mem_strictSet {t : α} : t ∈ strictSet n f ↔ n < f t := by
  simp [strictSet]

lemma scount_le_short (r c : ℕ) : scount n f pos r c ≤ (shortSet n f).card := by
  unfold scount
  apply card_le_card
  intro t ht
  simp only [belowSet, shortSet, mem_filter, mem_univ, true_and] at ht ⊢
  exact ht.2

lemma scount_split {r c c' : ℕ} (hcc : c ≤ c') :
    scount n f pos r c' = scount n f pos r c + (shortBetween n f pos r c c').card := by
  unfold scount shortBetween
  rw [← filter_card_add_filter_neg_card_eq_card
    (s := (belowSet pos r c').filter (fun t => f t < n)) (fun t => pos r t < c)]
  have e : ((belowSet pos r c').filter (fun t => f t < n)).filter (fun t => pos r t < c) =
      (belowSet pos r c).filter (fun t => f t < n) := by
    ext t
    simp only [belowSet, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  rw [e]

section Round

variable (hP : IsRoundPos k n f pos) (hcard : Fintype.card α = n)
include hP hcard

lemma image_row {r : ℕ} (hr : r < k) : univ.image (pos r) = range n := by
  apply eq_of_subset_of_card_le
  · intro c hc
    simp only [mem_image, mem_univ, true_and] at hc
    obtain ⟨t, rfl⟩ := hc
    exact mem_range.2 (hP.lt r hr t)
  · rw [card_image_of_injective _ (hP.inj r hr), card_univ, hcard, card_range]

lemma card_belowSet {r c : ℕ} (hr : r < k) (hc : c ≤ n) : (belowSet pos r c).card = c := by
  have himg : (belowSet pos r c).image (pos r) = range c := by
    ext x
    simp only [belowSet, mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hx
      have : x ∈ univ.image (pos r) := by
        rw [image_row hP hcard hr]; exact mem_range.2 (by omega)
      obtain ⟨t, _, rfl⟩ := mem_image.1 this
      exact ⟨t, hx, rfl⟩
  have := card_image_of_injective (belowSet pos r c) (hP.inj r hr)
  rw [himg, card_range] at this
  exact this.symm

lemma scount_add_lcount {r c : ℕ} (hr : r < k) (hc : c ≤ n) :
    scount n f pos r c + lcount n f pos r c = c := by
  unfold scount lcount
  rw [filter_card_add_filter_neg_card_eq_card]
  exact card_belowSet hP hcard hr hc

/-- Short tasks before column `c` in row `r + 1` are those of row `r` plus the long
tasks that cross column `c`. -/
lemma sc_cross {r c : ℕ} (hr : r + 1 < k) (hc : c ≤ n) :
    scount n f pos (r + 1) c = scount n f pos r c + (crossSet n f pos r c).card := by
  have h1 := scount_add_lcount hP hcard (r := r) (by omega) hc
  have h2 := scount_add_lcount hP hcard (r := r + 1) hr hc
  have h3 : lcount n f pos r c = lcount n f pos (r + 1) c + (crossSet n f pos r c).card := by
    unfold lcount crossSet
    rw [← filter_card_add_filter_neg_card_eq_card
      (s := (belowSet pos r c).filter (fun t => ¬ f t < n)) (fun t => pos (r + 1) t < c)]
    have e : ((belowSet pos r c).filter (fun t => ¬ f t < n)).filter
        (fun t => pos (r + 1) t < c) = (belowSet pos (r + 1) c).filter (fun t => ¬ f t < n) := by
      ext t
      simp only [belowSet, mem_filter, mem_univ, true_and]
      have := hP.step r hr t
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    rw [e]
  omega

lemma strict_moves {r : ℕ} (hr : r + 1 < k) {x : α} (hx : n < f x) :
    pos r x < pos (r + 1) x := by
  have := hP.step r hr x
  omega

lemma mem_cross_self {r : ℕ} (hr : r + 1 < k) {x : α} (hx : n < f x) :
    x ∈ crossSet n f pos r (pos (r + 1) x) := by
  have := strict_moves hP hcard hr hx
  simp only [crossSet, belowSet, mem_filter, mem_univ, true_and]
  exact ⟨⟨this, by omega⟩, lt_irrefl _⟩

lemma strict_step {r : ℕ} (hr : r + 1 < k) {x : α} (hx : n < f x) :
    scount n f pos r (pos r x) + (shortBetween n f pos r (pos r x) (pos (r + 1) x)).card
      + (crossSet n f pos r (pos (r + 1) x)).card
      = scount n f pos (r + 1) (pos (r + 1) x) := by
  have hpq := strict_moves hP hcard hr hx
  have hq : pos (r + 1) x ≤ n := le_of_lt (hP.lt (r + 1) hr x)
  rw [sc_cross hP hcard hr hq, scount_split (le_of_lt hpq)]

lemma step_ge {r : ℕ} (hr : r + 1 < k) {x : α} (hx : n < f x) :
    scount n f pos r (pos r x) + 1 ≤ scount n f pos (r + 1) (pos (r + 1) x) := by
  have h := strict_step hP hcard hr hx
  have : 1 ≤ (crossSet n f pos r (pos (r + 1) x)).card :=
    card_pos.2 ⟨x, mem_cross_self hP hcard hr hx⟩
  omega

/-- A strict task has exactly `r` short tasks before it in row `r`. -/
lemma strict_row (hshort : (shortSet n f).card + 1 ≤ k) {x : α} (hx : n < f x)
    {r : ℕ} (hr : r < k) : scount n f pos r (pos r x) = r := by
  have lo : ∀ r, r < k → r ≤ scount n f pos r (pos r x) := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have := step_ge hP hcard hr hx
      have := ih (by omega)
      omega
  have hi : ∀ i r, r + i < k →
      scount n f pos r (pos r x) + i ≤ scount n f pos (r + i) (pos (r + i) x) := by
    intro i
    induction i with
    | zero => intro r _; simp
    | succ i ih =>
      intro r hri
      have h1 := ih r (by omega)
      have h2 := step_ge hP hcard (r := r + i) (by omega) hx
      have e : r + (i + 1) = r + i + 1 := by omega
      rw [e]
      omega
  have h3 := hi (k - 1 - r) r (by omega)
  have e : r + (k - 1 - r) = k - 1 := by omega
  rw [e] at h3
  have h4 := scount_le_short (n := n) (f := f) (pos := pos) (k - 1) (pos (k - 1) x)
  have h5 := lo r hr
  omega

lemma strict_trans (hshort : (shortSet n f).card + 1 ≤ k) {x : α} (hx : n < f x)
    {r : ℕ} (hr : r + 1 < k) :
    (shortBetween n f pos r (pos r x) (pos (r + 1) x)).card = 0 ∧
      (crossSet n f pos r (pos (r + 1) x)).card = 1 := by
  have h := strict_step hP hcard hr hx
  have e1 := strict_row hP hcard hshort hx (r := r) (by omega)
  have e2 := strict_row hP hcard hshort hx hr
  have : 1 ≤ (crossSet n f pos r (pos (r + 1) x)).card :=
    card_pos.2 ⟨x, mem_cross_self hP hcard hr hx⟩
  omega

/-- No short task lies, in row `r`, between the old and the new column of a strict task. -/
lemma no_short_old (hshort : (shortSet n f).card + 1 ≤ k) {x : α} (hx : n < f x)
    {r : ℕ} (hr : r + 1 < k) {t : α} (ht : f t < n) :
    ¬ (pos r x ≤ pos r t ∧ pos r t < pos (r + 1) x) := by
  rintro ⟨h1, h2⟩
  have h0 := (strict_trans hP hcard hshort hx hr).1
  have hmem : t ∈ shortBetween n f pos r (pos r x) (pos (r + 1) x) := by
    simp only [shortBetween, belowSet, mem_filter, mem_univ, true_and]
    omega
  have := card_pos.2 ⟨t, hmem⟩
  omega

/-- No other long task that is before the new column of a strict task in row `r`
reaches that column or beyond in row `r + 1`. -/
lemma cross_one (hshort : (shortSet n f).card + 1 ≤ k) {x : α} (hx : n < f x)
    {r : ℕ} (hr : r + 1 < k) {t : α} (ht : ¬ f t < n) (htx : t ≠ x)
    (h1 : pos r t < pos (r + 1) x) : pos (r + 1) t < pos (r + 1) x := by
  by_contra hcon
  have hmem : t ∈ crossSet n f pos r (pos (r + 1) x) := by
    simp only [crossSet, belowSet, mem_filter, mem_univ, true_and]
    exact ⟨⟨h1, ht⟩, hcon⟩
  have hxm := mem_cross_self hP hcard hr hx
  obtain ⟨a, ha⟩ := card_eq_one.1 (strict_trans hP hcard hshort hx hr).2
  rw [ha, mem_singleton] at hmem hxm
  exact htx (hmem.trans hxm.symm)

/-- No short task lies, in row `r + 1`, strictly between the old and the new column
of a strict task. -/
lemma no_short_new (hshort : (shortSet n f).card + 1 ≤ k) {x : α} (hx : n < f x)
    {r : ℕ} (hr : r + 1 < k) {t : α} (ht : f t < n) :
    ¬ (pos r x < pos (r + 1) t ∧ pos (r + 1) t < pos (r + 1) x) := by
  rintro ⟨h1, h2⟩
  have hpq := strict_moves hP hcard hr hx
  have hpn : pos r x + 1 ≤ n := hP.lt r (by omega) x
  have a1 := sc_cross hP hcard hr hpn
  have a2 := scount_split (n := n) (f := f) (pos := pos) (r := r)
    (show pos r x ≤ pos r x + 1 by omega)
  have a3 := scount_split (n := n) (f := f) (pos := pos) (r := r + 1)
    (show pos r x + 1 ≤ pos (r + 1) x by omega)
  have hxc : x ∈ crossSet n f pos r (pos r x + 1) := by
    simp only [crossSet, belowSet, mem_filter, mem_univ, true_and]
    omega
  have c1 := card_pos.2 ⟨x, hxc⟩
  have hmem : t ∈ shortBetween n f pos (r + 1) (pos r x + 1) (pos (r + 1) x) := by
    simp only [shortBetween, belowSet, mem_filter, mem_univ, true_and]
    omega
  have c2 := card_pos.2 ⟨t, hmem⟩
  have e1 := strict_row hP hcard hshort hx (r := r) (by omega)
  have e2 := strict_row hP hcard hshort hx hr
  omega

/-- No short task lies between two strict tasks in the same row. -/
lemma no_short_between (hshort : (shortSet n f).card + 1 ≤ k) {x y : α} (hx : n < f x)
    (hy : n < f y) {r : ℕ} (hr : r < k) {t : α} (ht : f t < n) :
    ¬ (pos r x < pos r t ∧ pos r t < pos r y) := by
  rintro ⟨h1, h2⟩
  have a := scount_split (n := n) (f := f) (pos := pos) (r := r)
    (show pos r x ≤ pos r y by omega)
  have hmem : t ∈ shortBetween n f pos r (pos r x) (pos r y) := by
    simp only [shortBetween, belowSet, mem_filter, mem_univ, true_and]
    omega
  have c := card_pos.2 ⟨t, hmem⟩
  have e1 := strict_row hP hcard hshort hx hr
  have e2 := strict_row hP hcard hshort hy hr
  omega

/-- Strict tasks keep their order from row to row. -/
lemma order_step (hshort : (shortSet n f).card + 1 ≤ k) {x y : α} (hx : n < f x)
    (hy : n < f y) {r : ℕ} (hr : r + 1 < k) (hxy : pos r x < pos r y) :
    pos (r + 1) x < pos (r + 1) y := by
  have hmy := strict_moves hP hcard hr hy
  have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  exact cross_one hP hcard hshort hy hr (by omega) hne (by omega)

/-- A strict task reaches at most the old column of any later strict task. -/
lemma interleave (hshort : (shortSet n f).card + 1 ≤ k) {x y : α} (hx : n < f x)
    (hy : n < f y) {r : ℕ} (hr : r + 1 < k) (hxy : pos r x < pos r y) :
    pos (r + 1) x ≤ pos r y := by
  by_contra hcon
  have hne : y ≠ x := by rintro rfl; exact lt_irrefl _ hxy
  have h1 := cross_one hP hcard hshort hx hr (by omega) hne (by omega)
  have h2 := order_step hP hcard hshort hx hy hr hxy
  omega

lemma order_all (hshort : (shortSet n f).card + 1 ≤ k) {x y : α} (hx : n < f x)
    (hy : n < f y) (hxy : pos 0 x < pos 0 y) : ∀ r, r < k → pos r x < pos r y := by
  intro r
  induction r with
  | zero => intro _; exact hxy
  | succ r ih =>
    intro hr
    exact order_step hP hcard hshort hx hy hr (ih (by omega))

lemma order_le (hshort : (shortSet n f).card + 1 ≤ k) {x y : α} (hx : n < f x)
    (hy : n < f y) (hxy : pos 0 x ≤ pos 0 y) {r : ℕ} (hr : r < k) : pos r x ≤ pos r y := by
  rcases Nat.lt_or_eq_of_le hxy with h | h
  · exact le_of_lt (order_all hP hcard hshort hx hy h r hr)
  · have : x = y := hP.inj 0 (by omega) h
    rw [this]

/-- After `i` rows a strict task is at most at the old column of a strict task with
at least `i` strict tasks from `x` (inclusive) to `y` (exclusive) in row `0`. -/
lemma chain (hshort : (shortSet n f).card + 1 ≤ k) {x : α} (hx : n < f x) :
    ∀ i, ∀ y, n < f y → pos 0 x ≤ pos 0 y → ∀ r, i ≤ (between0 n f pos x y).card →
      r + i < k → pos (r + i) x ≤ pos r y := by
  intro i
  induction i with
  | zero =>
    intro y hy hxy r _ hr
    exact order_le hP hcard hshort hx hy hxy hr
  | succ i ih =>
    intro y hy hxy r hcardi hri
    have hne : (between0 n f pos x y).Nonempty := card_pos.1 (by omega)
    obtain ⟨u, hu⟩ := hne
    simp only [between0, mem_filter, mem_strictSet] at hu
    obtain ⟨_, hu1, hu2⟩ := hu
    have hxlt : pos 0 x < pos 0 y := by omega
    -- the strict task just before `y`
    set Pset := (strictSet n f).filter (fun u => pos 0 u < pos 0 y) with hPset
    have hxP : x ∈ Pset := by
      simp only [hPset, mem_filter, mem_strictSet]; exact ⟨hx, hxlt⟩
    obtain ⟨w, hwP, hwmax⟩ := exists_max_image Pset (pos 0) ⟨x, hxP⟩
    simp only [hPset, mem_filter, mem_strictSet] at hwP
    have hxw : pos 0 x ≤ pos 0 w := hwmax x hxP
    have hsub : (between0 n f pos x y).erase w ⊆ between0 n f pos x w := by
      intro v hv
      simp only [mem_erase, between0, mem_filter, mem_strictSet] at hv ⊢
      obtain ⟨hvw, hv, h1, h2⟩ := hv
      have hvP : v ∈ Pset := by
        simp only [hPset, mem_filter, mem_strictSet]; exact ⟨hv, h2⟩
      have hle := hwmax v hvP
      have hne : pos 0 v ≠ pos 0 w := fun h => hvw (hP.inj 0 (by omega) h)
      exact ⟨hv, h1, lt_of_le_of_ne hle hne⟩
    have hwmem : w ∈ between0 n f pos x y := by
      simp only [between0, mem_filter, mem_strictSet]; exact ⟨hwP.1, hxw, hwP.2⟩
    have hc1 := card_erase_of_mem hwmem
    have hc2 := card_le_card hsub
    have ih' := ih w hwP.1 hxw (r + 1) (by omega) (by omega)
    have hwy := interleave hP hcard hshort hwP.1 hy (r := r) (by omega)
      (order_all hP hcard hshort hwP.1 hy hwP.2 r (by omega))
    have e : r + (i + 1) = r + 1 + i := by omega
    rw [e]
    omega

lemma advance {z : α} {b : ℕ} (hz : n + b ≤ f z) :
    ∀ i r, r + i < k → pos r z + i * b ≤ pos (r + i) z := by
  intro i
  induction i with
  | zero => intro r _; simp
  | succ i ih =>
    intro r hri
    have h1 := ih r (by omega)
    have h2 := hP.step (r + i) (by omega) z
    have e : r + (i + 1) = r + i + 1 := by omega
    have e2 : (i + 1) * b = i * b + b := Nat.succ_mul i b
    rw [e, e2]
    omega

end Round

/-- **No round schedule (Section 2).** -/
theorem no_round_pos (hcard : Fintype.card α = n) (hshort : (shortSet n f).card + 1 ≤ k)
    (hstrict : (strictSet n f).card + 2 ≤ k) {b : ℕ} {z T : α} (hzs : n < f z)
    (hz : n + b ≤ f z)
    (hd : ∀ t, f t < n → t ≠ T → n < f t + (strictSet n f).card * b) :
    ¬ ∃ pos : ℕ → α → ℕ, IsRoundPos k n f pos := by
  rintro ⟨pos, hP⟩
  set S := strictSet n f with hS
  set s := S.card with hs
  have hzS : z ∈ S := mem_strictSet.2 hzs
  obtain ⟨x1, hx1S, hx1min⟩ := exists_min_image S (pos 0) ⟨z, hzS⟩
  obtain ⟨xm, hxmS, hxmmax⟩ := exists_max_image S (pos 0) ⟨z, hzS⟩
  have hx1 : n < f x1 := mem_strictSet.1 hx1S
  have hxm : n < f xm := mem_strictSet.1 hxmS
  have hk0 : 0 < k := by omega
  -- counts of strict tasks between x1, z and xm
  have hD1m : between0 n f pos x1 xm = S.erase xm := by
    ext u
    simp only [between0, mem_filter, mem_erase, hS]
    constructor
    · rintro ⟨hu, _, h2⟩
      exact ⟨fun h => by rw [h] at h2; exact lt_irrefl _ h2, hu⟩
    · rintro ⟨hne, hu⟩
      have h1 := hx1min u hu
      have h2 := hxmmax u hu
      have h3 : pos 0 u ≠ pos 0 xm := fun h => hne (hP.inj 0 hk0 h)
      exact ⟨hu, h1, lt_of_le_of_ne h2 h3⟩
  have hsplit : (between0 n f pos x1 z).card + (between0 n f pos z xm).card = s - 1 := by
    have := filter_card_add_filter_neg_card_eq_card
      (s := between0 n f pos x1 xm) (fun u => pos 0 u < pos 0 z)
    rw [hD1m, card_erase_of_mem hxmS] at this
    have e1 : (S.erase xm).filter (fun u => pos 0 u < pos 0 z) = between0 n f pos x1 z := by
      ext u
      simp only [between0, mem_filter, mem_erase, hS]
      constructor
      · rintro ⟨⟨_, hu⟩, h⟩; exact ⟨hu, hx1min u hu, h⟩
      · rintro ⟨hu, _, h⟩
        refine ⟨⟨fun he => ?_, hu⟩, h⟩
        rw [he] at h
        exact absurd (hxmmax z hzS) (not_le.2 h)
    have e2 : (S.erase xm).filter (fun u => ¬ pos 0 u < pos 0 z) = between0 n f pos z xm := by
      ext u
      simp only [between0, mem_filter, mem_erase, hS, not_lt]
      constructor
      · rintro ⟨⟨hne, hu⟩, h⟩
        have h3 : pos 0 u ≠ pos 0 xm := fun h' => hne (hP.inj 0 hk0 h')
        exact ⟨hu, h, lt_of_le_of_ne (hxmmax u hu) h3⟩
      · rintro ⟨hu, h, h2⟩
        exact ⟨⟨fun he => by rw [he] at h2; exact lt_irrefl _ h2, hu⟩, h⟩
    rw [e1, e2] at this
    exact this
  set j := (between0 n f pos x1 z).card with hj
  have hs1 : 1 ≤ s := card_pos.2 ⟨z, hzS⟩
  -- at transitions j and j+1 every moving short task is T
  have key : ∀ r, j ≤ r → r ≤ j + 1 → ∀ t, f t < n → pos (r + 1) t < pos (r + 1) x1 →
      pos r xm < pos r t → t = T := by
    intro r hjr hrj t ht h1 h2
    have hr : r + 1 < k := by omega
    have gi : pos (r + 1) t ≤ pos r x1 := by
      by_contra hc
      exact no_short_new hP hcard hshort hx1 hr ht ⟨by omega, h1⟩
    have gii : pos (r + 1) xm ≤ pos r t := by
      by_contra hc
      exact no_short_old hP hcard hshort hxm hr ht ⟨le_of_lt h2, by omega⟩
    have down := chain hP hcard hshort hx1 j z hzs (hx1min z hzS) (r - j) (le_of_eq hj)
      (by omega)
    have up := chain hP hcard hshort hzs (s - 1 - j) xm hxm (hxmmax z hzS) (r + 1)
      (by omega) (by omega)
    have adv := advance hP hcard hz s (r - j) (by omega)
    have e1 : r - j + j = r := by omega
    have e2 : r + 1 + (s - 1 - j) = r - j + s := by omega
    rw [e1] at down
    rw [e2] at up
    have hst := hP.step r hr t
    by_contra hne
    have := hd t ht hne
    omega
  -- the mover at transition r
  have mover : ∀ r, r + 1 < k → ∃ t, f t < n ∧ pos (r + 1) t < pos (r + 1) x1 ∧
      pos r xm < pos r t := by
    intro r hr
    have c0 := strict_row hP hcard hshort hx1 (r := r) (by omega)
    have c1 := strict_row hP hcard hshort hx1 hr
    unfold scount at c0 c1
    have hnsub : ¬ ((belowSet pos (r + 1) (pos (r + 1) x1)).filter (fun t => f t < n) ⊆
        (belowSet pos r (pos r x1)).filter (fun t => f t < n)) := by
      intro hsub
      have := card_le_card hsub
      omega
    obtain ⟨t, htin, htout⟩ := not_subset.1 hnsub
    simp only [belowSet, mem_filter, mem_univ, true_and, not_and] at htin htout
    obtain ⟨hA, hB⟩ := htin
    refine ⟨t, hB, hA, ?_⟩
    have hne1 : pos r t ≠ pos r x1 := by
      intro h
      have e := hP.inj r (by omega) h
      rw [e] at hB
      omega
    have hlt1 : pos r x1 < pos r t := by
      have hge : ¬ pos r t < pos r x1 := fun h => htout h hB
      omega
    have hne2 : pos r t ≠ pos r xm := by
      intro h
      have e := hP.inj r (by omega) h
      rw [e] at hB
      omega
    by_contra hc
    exact no_short_between hP hcard hshort hx1 hxm (r := r) (by omega) hB ⟨hlt1, by omega⟩
  have hj1 : j + 1 + 1 < k := by omega
  obtain ⟨t1, ht1, a1, _⟩ := mover j (by omega)
  obtain ⟨t2, ht2, _, b2⟩ := mover (j + 1) hj1
  have e1 := key j le_rfl (by omega) t1 ht1 a1 (by assumption)
  have e2 := key (j + 1) (by omega) le_rfl t2 ht2 (by assumption) b2
  rw [e1] at a1
  rw [e2] at b2
  have := order_le hP hcard hshort hx1 hxm (hx1min xm hxmS) (r := j + 1) (by omega)
  omega

end Problem02
