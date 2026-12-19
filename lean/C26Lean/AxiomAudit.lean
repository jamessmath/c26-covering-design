import C26Lean

/-!
# Complete Axiom Audit for Pilot 1 + Milestone 2/3 Targets

Prints all axioms depended upon by every exported theorem.
Permitted axioms: only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
or empty axiom set (`no axioms`). `Lean.ofReduceBool` (`native_decide`), `sorryAx`,
and custom axioms are strictly forbidden.
-/

-- Pilot 1: Core definitions & padding
#print axioms C26.blockCard_eq_imp_exists_nodup
#print axioms C26.covers_of_ordered
#print axioms C26.no_covering_zero
#print axioms C26.Covering26_9_3.pad
#print axioms C26.no_covering_le_38_of_no_38

-- Pilot 1: Explicit 39-block upper bound
#print axioms C26.cover39_card_eq
#print axioms C26.cover39_covers_ordered
#print axioms C26.cover39
#print axioms C26.exists_covering_39

-- Pilot 1: Closing arithmetic & local cap
#print axioms C26.closing_cut_contradiction
#print axioms C26.closing_cut_margin
#print axioms C26.profile_P1_contradiction
#print axioms C26.profile_P2_contradiction
#print axioms C26.profile_P3_P4_contradiction
#print axioms C26.profile_P5_contradiction
#print axioms C26.local_cap_audit_equality_forced
#print axioms C26.local_cap_audit_summed
#print axioms C26.local_cap_audit_per_position
#print axioms C26.local_cap_audit_per_position_le2
#print axioms C26.conditional_closing_contradiction

-- Milestone 2: Baseline counting directly from `Covering26_9_3 38`
#print axioms C26.pairMult_ge_four
#print axioms C26.sum_pairMult_eq_eight_deg
#print axioms C26.eight_mul_deg_eq
#print axioms C26.deg_ge_thirteen
#print axioms C26.pointExc_eq
#print axioms C26.sum_deg_eq_342
#print axioms C26.sum_degExc_eq_four
#print axioms C26.numExc_le_four
#print axioms C26.blockCard_isReg_eq
#print axioms C26.eIn_add_eOut_of_reg
#print axioms C26.cut_budget

-- Milestone 2: Link13 construction & incidence bridges
#print axioms C26.mkLink13
#print axioms C26.mkLink13_deg_eq_pairMult
#print axioms C26.mkLink13_inter_eq_tripleMult

-- Milestone 2/3: Concrete PG(2,3) & Lemma 2.5 rigidity
#print axioms C26.pg23_line_card
#print axioms C26.pg23_point_deg
#print axioms C26.pg23_inter_eq_one
#print axioms C26.three_mul_lineMult_add_lineExtra
#print axioms C26.count_singleton_lines
#print axioms C26.pg23_rigidity
#print axioms C26.inter_eq_one_or_four_of_deg4
#print axioms C26.point_deg_eq_four_add_dirtyExtra
#print axioms C26.count_inA_eq_six

-- Milestone 2/3: Dirty-Block Star Lemma & Conditional Main Theorem
#print axioms C26.tripleMult_one_or_four_of_pairExc_zero
#print axioms C26.regular_eIn_le_one
#print axioms C26.conditional_no_covering_38
#print axioms C26.conditional_C26_9_3_eq_39
