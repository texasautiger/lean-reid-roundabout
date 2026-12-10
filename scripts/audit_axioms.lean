/-
Axiom audit for ReidRoundabout. Run via: `lake env lean scripts/audit_axioms.lean`.
Every line should report only [propext, Classical.choice, Quot.sound].
-/
import ReidRoundabout

#print axioms ReidRoundabout.exists_isRdContinuous_restrictIcc
#print axioms TimeScale.Symplectic.symW
#print axioms TimeScale.Symplectic.fromRows_conjTranspose_symW_mul
#print axioms TimeScale.Symplectic.IsAdmissibleSymp
#print axioms TimeScale.Symplectic.sympIntegrand
#print axioms TimeScale.Symplectic.sympFunctional
#print axioms TimeScale.Symplectic.IsPosDefSymp
#print axioms TimeScale.Symplectic.IsDenseNormal
#print axioms TimeScale.Symplectic.HasNoFocalPointsIcc
#print axioms TimeScale.Symplectic.IsRiccatiSolOn
#print axioms TimeScale.Symplectic.HasNoFocalPointsIcc.hasNoFocalPoints
#print axioms TimeScale.Symplectic.picone_F1
#print axioms TimeScale.Symplectic.picone_F2
#print axioms TimeScale.Symplectic.picone_algebra
#print axioms TimeScale.Symplectic.picone_pointwise
#print axioms TimeScale.Symplectic.isRiccatiSolOn_of_conjoinedBasis
#print axioms TimeScale.Symplectic.exists_conjoinedBasis_of_isRiccatiSolOn
#print axioms TimeScale.Symplectic.reid_iii_iff_iv
#print axioms TimeScale.Symplectic.inv_mul_eq_of_hasMDerivAt
#print axioms TimeScale.Symplectic.HasMDerivAt.restrictIcc
#print axioms TimeScale.Symplectic.sympPicone_piece
#print axioms TimeScale.Symplectic.sympPicone_integral
#print axioms TimeScale.Symplectic.sympPicone_rem_zero
#print axioms TimeScale.Symplectic.isPosDefSymp_of_conjoinedBasis
#print axioms TimeScale.Symplectic.isPosDefSymp_of_isRiccatiSolOn
#print axioms TimeScale.Symplectic.fromRows_conjTranspose_Mmat_mul
#print axioms TimeScale.Symplectic.deltaIntegral_sympIntegrand_of_isMSolution
#print axioms TimeScale.Symplectic.exists_cutoff_solution
#print axioms TimeScale.Symplectic.IsPosDefSymp.eq_zero_of_eq_zero
#print axioms TimeScale.Symplectic.isUnit_principalSol_of_isPosDefSymp
#print axioms TimeScale.Symplectic.ker_subset_principalSol_of_isPosDefSymp
#print axioms TimeScale.Symplectic.isHermitian_mul_pinv_mul_of_ker
#print axioms TimeScale.Symplectic.exists_jump_principal
#print axioms TimeScale.Symplectic.posSemidef_principalSol_of_isPosDefSymp
#print axioms TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp
#print axioms TimeScale.Symplectic.posSemidef_B_of_isPosDefSymp
#print axioms TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp_of_normal
#print axioms TimeScale.Symplectic.deltaIntegral_sympBil
#print axioms TimeScale.Symplectic.conjTranspose_mul_eq_zero_of_reach
#print axioms TimeScale.Symplectic.exists_isPosDefSympEps
#print axioms TimeScale.Symplectic.exists_conjoinedBasis_of_isPosDefSymp
#print axioms TimeScale.Symplectic.reid_i_iff_iii
#print axioms TimeScale.Symplectic.picone_step
#print axioms TimeScale.Symplectic.picone_scattered
#print axioms TimeScale.Symplectic.piconeP_le_deltaIntegral
#print axioms TimeScale.Symplectic.sympFunctional_split
#print axioms TimeScale.Symplectic.piconeP_le_of_noFocal
#print axioms TimeScale.Symplectic.isPosDefSymp_of_noFocal
#print axioms TimeScale.Symplectic.isPosDefSymp_of_isDisconjugate
#print axioms TimeScale.Symplectic.reid_i_iff_ii
#print axioms TimeScale.Inequalities.HamHyp.isSymplecticSys
#print axioms TimeScale.Inequalities.HamHyp.ham_rel
#print axioms TimeScale.Inequalities.HamHyp.sympIntegrand_eq
#print axioms TimeScale.Symplectic.IsAdmissibleSymp.restrict
#print axioms TimeScale.Symplectic.IsAdmissibleSymp.exists_max
#print axioms TimeScale.Inequalities.HamHyp.deltaIntegral_piece
#print axioms TimeScale.Inequalities.HamHyp.two_re_le_of_admissible
#print axioms TimeScale.Inequalities.HamHyp.qf_inv_le_of_admissible
#print axioms TimeScale.Inequalities.HamHyp.isPosDefSymp
#print axioms TimeScale.Inequalities.HamHyp.isDisconjugate
