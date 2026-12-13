module

import all Core
import all Extras
import all Reductions
import all Theorems
import all Appendix
import all GMM
import Lean.Util.CollectAxioms

/-!
Audit every declaration in the compiled project modules, following its axiom
dependencies transitively. Only Lean's usual classical foundational axioms
are allowed. This is additional to kernel type checking, and does not replace
a human check that a theorem's statement matches the intended mathematics.
-/

open Lean Elab Command

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut mathematical : Nat := 0
  for modName in [`Core, `Extras, `Reductions, `Theorems, `Appendix, `GMM] do
    let some idx := env.getModuleIdx? modName
      | throwError "Missing module {modName}"
    let some data := env.header.moduleData[idx.toNat]?
      | throwError "Missing module data for {modName}"
    if modName != `GMM && data.constNames.isEmpty then
      throwError "Module {modName} contributed no declarations"
    logInfo m!"Checking {modName} ({data.constNames.size} declarations)"
    for name in data.constNames do
      let axioms ← Lean.collectAxioms name
      let unexpected := axioms.filter fun a => !allowed.contains a
      unless unexpected.isEmpty do
        throwError "Unexpected axioms for {name}: {unexpected}"
      if (`GMM).isPrefixOf name then
        mathematical := mathematical + 1
      count := count + 1
  if mathematical = 0 then
    throwError "No project declarations found."
  logInfo m!"Audited {count} module declarations, including {mathematical} names beginning with GMM. Only propext, Classical.choice, Quot.sound allowed."

#print axioms GMM.PSD.integral_density_eq_one
#print axioms GMM.PSD.integral_background_eq_one
#print axioms GMM.OrthonormalReferences.fittedDensity
#print axioms GMM.OrthonormalReferences.fittedDensity_pos
#print axioms GMM.OrthonormalReferences.fitted_relativeLoss_bounds
#print axioms GMM.SquareRoot.normalized_sq_error_le
#print axioms GMM.SquareRoot.normalized_abs_integral_sq_le
#print axioms GMM.SquareRoot.normalized_square_density_certificate
#print axioms GMM.kl_integral_eq_relativeRisk_add
#print axioms GMM.paper_kl_budget
#print axioms GMM.Parameters.covariance_log_bound
#print axioms GMM.Parameters.exp_error_le_sq_of_degree
#print axioms GMM.AffineHermite.references
#print axioms GMM.TensorHermite.card_index
#print axioms GMM.HermiteApproximation.hermiteBasis
#print axioms GMM.GaussianHermite.univariate_gaussian_approximation_weighted
#print axioms GMM.RelativeGaussian.affineLogRatio_second_moment_covariance
#print axioms GMM.RelativeBounds.affineLogRatio_second_moment_le
#print axioms GMM.Assembly.exists_psd_kl_witness
#print axioms GMM.Floor.hellinger_to_kl_floor
#print axioms GMM.ModelLipschitz.modelLoss_lipschitz
#print axioms GMM.ModelConcentration.uniform_model_deviation
#print axioms GMM.ModelOptimization.empirical_optimization_accuracy
#print axioms GMM.Learner.mixture_learner_tv_failure
#print axioms GMM.Rejection.normalized_acceptedMeasure
#print axioms GMM.Rejection.geometric_proposalCount_expectation
#print axioms GMM.GaussianDiagonalization.relativeDensity_eq_diagonal
#print axioms GMM.TensorApproximation.diagonal_gaussian_approximation
#print axioms GMM.GaussianApproximation.exists_coefficients
#print axioms GMM.GaussianApproximation.root_error_integrable
#print axioms GMM.GaussianCertificates.positiveLog_moment_le
#print axioms GMM.GaussianLearner.exists_kl_witness
#print axioms GMM.GaussianLearner.learnedDensity_kl_integrable
#print axioms GMM.GaussianLearner.fit_kl_tv_failure
#print axioms GMM.GaussianLearner.fit_tv_failure_default
#print axioms GMM.GaussianExamples.exact_reference_coverage
#print axioms GMM.GaussianExamples.exact_references_fit_tv_failure_default
#print axioms GMM.ModelRejection.learned_normalized_acceptedMeasure
#print axioms GMM.RejectionProcess.firstSuccessIndex_map_eq_geometric
#print axioms GMM.RejectionProcess.firstSuccessIndex_expected_proposals
#print axioms GMM.ModelRejection.fitted_repeated_trials

#print axioms GMM.MainResults.general
#print axioms GMM.MainResults.well_conditioned
#print axioms GMM.HermiteEnvelope.proposition_B3

#print axioms GMM.IKReduction.coverage
#print axioms GMM.WarmStart.fit_from_population
#print axioms GMM.Whitening.fromMatrix_spec
#print axioms GMM.Whitening.fromMatrix_measurable
#print axioms GMM.WellIID.regular_of_decoders
#print axioms GMM.GaussianEven.linear_gaussian_certificate
#print axioms GMM.Quadratic.bilinearHC
#print axioms GMM.Quadratic.claim_D3_quadratic
#print axioms GMM.Anchors.SOS.iff_finite_sum
#print axioms GMM.SharpKL.claim_A7_integral
#print axioms GMM.SharpMoment.claim_A8
#print axioms GMM.SharpMoment.lemma_A6
#print axioms GMM.Floor.lemma_A10
#print axioms GMM.RotatedEnergy.claim_A1_spectral
#print axioms GMM.MatrixEnergy.claim_A1
#print axioms GMM.MatrixEnergy.claim_A5
#print axioms GMM.General.total_from_decoder
#print axioms GMM.WarmStart.Plan.warm_resources
#print axioms GMM.WarmStart.Plan.total_resources
#print axioms GMM.WarmStart.Plan.wellExponent_le
#print axioms GMM.IID.fit_from_decoder
#print axioms GMM.WellIID.fit_from_decoders
#print axioms GMM.FirstAccepted.law
#print axioms GMM.UniformTrial.coordinate_sampler
#print axioms GMM.UniformTrial.learned_sampler
#print axioms GMM.Wald.expected
#print axioms GMM.BlockSampler.learned
#print axioms GMM.SamplingCost.block_work
#print axioms GMM.Paper.theorem_1_3
#print axioms GMM.Paper.theorem_1_5

#print axioms GMM.Floor.claim_A11
#print axioms GMM.Floor.claim_A12
#print axioms GMM.RotatedTilt.claim_A2
#print axioms GMM.DetEnergy.claim_A3
#print axioms GMM.MatrixEnergy.claim_A4
#print axioms GMM.Paper.lemma_C3
#print axioms GMM.Paper.lemma_3_1
#print axioms GMM.SharpRelative.lemma_C4
#print axioms GMM.BlockSampler.acceptance_formula
#print axioms GMM.BlockSampler.weighted_cost
#print axioms GMM.Wald.coordinate_cost
#print axioms GMM.WarmStart.standardPlan
#print axioms GMM.IID.coverage_from_decoder
#print axioms GMM.WellIID.lemma_D1
