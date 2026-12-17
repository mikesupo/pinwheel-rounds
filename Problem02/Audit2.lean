/-
S.A.I.L. Problem 02, Lean build Stage 2 (Claude). Axiom audit: every theorem and lemma
of the eight Stage 2 modules, in file order (Stage 1 keeps its own Audit.lean).
-/
import Problem02.Controls2

-- Visits
#print axioms Problem02.VisitData.left_inv
#print axioms Problem02.natWord_val
#print axioms Problem02.VisitData.word_at
#print axioms Problem02.mono_of_gap
#print axioms Problem02.VisitData.schedule
#print axioms Problem02.VisitData.first_row
#print axioms Problem02.VisitData.round
#print axioms Problem02.VisitData.rev
#print axioms Problem02.rev_gap
#print axioms Problem02.natWord_rev
#print axioms Problem02.slot_gap
#print axioms Problem02.slot_lt
#print axioms Problem02.slot_inv
#print axioms Problem02.slot_row
-- Columns
#print axioms Problem02.Par.facts
#print axioms Problem02.Hc_succ
#print axioms Problem02.Hc_mono
#print axioms Problem02.Hc_lt
#print axioms Problem02.E_drop
#print axioms Problem02.hF_eq
#print axioms Problem02.hF_lt
#print axioms Problem02.hF_le
#print axioms Problem02.colF_mono
#print axioms Problem02.colF_bounds
#print axioms Problem02.colF_left
#print axioms Problem02.colF_right
#print axioms Problem02.right_zone
#print axioms Problem02.Hc_le_N
#print axioms Problem02.left_bound
#print axioms Problem02.left_width
-- Sec3
#print axioms Problem02.s3row_0
#print axioms Problem02.s3row_1
#print axioms Problem02.s3row_2
#print axioms Problem02.s3row_3
#print axioms Problem02.s3row_ge
#print axioms Problem02.s3col_0
#print axioms Problem02.s3col_1
#print axioms Problem02.s3col_2
#print axioms Problem02.s3col_3
#print axioms Problem02.s3col_E
#print axioms Problem02.s3col_Fm
#print axioms Problem02.s3col_Ft
#print axioms Problem02.s3col_X
#print axioms Problem02.s3col_Z
#print axioms Problem02.task_cases
-- Sec3Proof
#print axioms Problem02.Hc_ge
#print axioms Problem02.s3_bounds
#print axioms Problem02.s3left_ok
#print axioms Problem02.s3right_ok
#print axioms Problem02.s3_inv
#print axioms Problem02.famReq_eq
#print axioms Problem02.s3_gap
#print axioms Problem02.s3_visits
#print axioms Problem02.s3_last
#print axioms Problem02.sec3_schedule
-- Relaxed
#print axioms Problem02.rxcol_0
#print axioms Problem02.rxcol_1
#print axioms Problem02.rxcol_S
#print axioms Problem02.rxcol_Fm
#print axioms Problem02.rxcol_Ft
#print axioms Problem02.rxcol_X
#print axioms Problem02.rxcol_Z
#print axioms Problem02.rx_cases
#print axioms Problem02.rx_short
#print axioms Problem02.rx_bounds
#print axioms Problem02.rx_inv
#print axioms Problem02.rx_gap
#print axioms Problem02.rx_visits
#print axioms Problem02.relaxed_round
#print axioms Problem02.corollary2
-- Window
#print axioms Problem02.window_iff
-- Theorems
#print axioms Problem02.kB_fam
#print axioms Problem02.kD_fam
#print axioms Problem02.kReq_fam
#print axioms Problem02.params_exist
#print axioms Problem02.famReq_le
#print axioms Problem02.famReq_pos
#print axioms Problem02.theorem1
#print axioms Problem02.theorem1_window
#print axioms Problem02.counterexample_short_window
#print axioms Problem02.corollary2_kn
#print axioms Problem02.corollary2_window
-- Controls2
#print axioms Problem02.sec3Word_5_15
#print axioms Problem02.rxWord_5_15
#print axioms Problem02.kReq_5_15
#print axioms Problem02.sec3Word_6_14
#print axioms Problem02.rxWord_6_14
#print axioms Problem02.kReq_6_14
#print axioms Problem02.sec3Word_6_18
#print axioms Problem02.rxWord_6_18
#print axioms Problem02.kReq_6_18
#print axioms Problem02.sec3Word_7_17
#print axioms Problem02.rxWord_7_17
#print axioms Problem02.kReq_7_17
