module

public import MMS10k.RationalCertsAndMain

public section

/-!
# Module 6: Fail-Closed `#print axioms` Audit

Verifies that EVERY exported theorem across Modules 1–5 depends strictly on the standard Lean 4
axioms `⊆ [propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom axioms.
-/

-- Module 1 (PeriodicityAndSetup)
#print axioms MMS10k.mms_k_one
#print axioms MMS10k.nonnegSubsetCountOn_split_at
#print axioms MMS10k.mms_periodicity
#print axioms MMS10k.mms_of_strip

-- Module 2 (QuarticMomentsAndWeakMMS)
#print axioms MMS10k.cantelli_neg_bound
#print axioms MMS10k.cantelli_nonneg
#print axioms MMS10k.cantelli_lt_bound
#print axioms MMS10k.quartic_indicator_P2
#print axioms MMS10k.quartic_indicator_P173
#print axioms MMS10k.quartic_indicator_P85
#print axioms MMS10k.skew_quartic_nonneg_bound
#print axioms MMS10k.quartic_nonneg_bound
#print axioms MMS10k.subsetSum_moment_1
#print axioms MMS10k.subsetSum_moment_2_zero_sum
#print axioms MMS10k.subsetSum_variance
#print axioms MMS10k.subsetSum_moment_3_zero_sum
#print axioms MMS10k.subsetSum_moment_4_zero_sum
#print axioms MMS10k.weak_mms_finset
#print axioms MMS10k.c0_strictAnti_m
#print axioms MMS10k.c0_ge_571_of_k_ge_80

-- Module 3 (MomentEnvelopeAndEnergy)
#print axioms MMS10k.asymmetric_moment_envelope
#print axioms MMS10k.mms_of_large_neg
#print axioms MMS10k.mms_of_small_extremes
#print axioms MMS10k.mms_of_skew_quartic_I
#print axioms MMS10k.mms_of_skew_quartic_II
#print axioms MMS10k.mms_of_small_max
#print axioms MMS10k.heavy_positive_or_mms

-- Module 4 (JohnsonAndAbelCounting)
#print axioms MMS10k.downOp_contraction_one_step
#print axioms MMS10k.downOp_contraction
#print axioms MMS10k.expander_mixing_downUp
#print axioms MMS10k.vYU_strictAnti_n
#print axioms MMS10k.vYU_le_5531_of_k_ge_80
#print axioms MMS10k.cantelli_deg_bound
#print axioms MMS10k.downUp_tail_bound
#print axioms MMS10k.abel_three_layer_closure

-- Module 5 (RationalCertsAndMain)
#print axioms MMS10k.sos_P2_verified
#print axioms MMS10k.sos_P173_verified
#print axioms MMS10k.sos_P85_verified
#print axioms MMS10k.uniform_step3_k_ge_80_verified
#print axioms MMS10k.step3_k_2_to_21_verified
#print axioms MMS10k.step3_k_22_to_41_verified
#print axioms MMS10k.step3_k_42_to_61_verified
#print axioms MMS10k.step3_k_62_to_79_verified
#print axioms MMS10k.step3_all_k_2_to_79
#print axioms MMS10k.mms_heavy_strip_k_ge_80
#print axioms MMS10k.mms_heavy_strip_k_le_79
#print axioms MMS10k.mms_strip_10k_11k
#print axioms MMS10k.manickam_miklos_singhi_ten_k
#print axioms MMS10k.manickam_miklos_singhi_ten_k_fintype
