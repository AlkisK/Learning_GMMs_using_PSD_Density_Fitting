# Manuscript correspondence

Chen and Kalavasis, *Learning Gaussian Mixture Models using PSD Density Fitting*, 13 December 2026. All names below have the prefix `GMM.`. Lean statements sometimes combine steps or use equivalent squared, spectral or integral forms. The public theorems give explicit upper bounds instead of asymptotic notation.

## Guide to the checked statements

| Paper | Entry points | Content |
|---|---|---|
| 1.3 | `Paper.theorem_1_3`, `IID.fit_from_decoder` | Independent observed blocks, independent seeds, fresh fitting rows, TV, conditional sampler and resource bounds. |
| 1.5 | `Paper.theorem_1_5`, `WellIID.fit_from_decoders` | Two unit-scale decoders, observable trials, independently drawn anchor indices, fresh fitting rows, TV, sampler and costs. |
| 1.6, 3.1 | `Paper.lemma_3_1` | For every degree, the exponential approximation bound with constants 5/16, 1/6 and 1/3. A coefficient vector on total-degree Hermite indices represents the polynomial. |
| 1.7, 1.10, 4.2, A.10–A.12 | `Floor.lemma_A10`, `Floor.claim_A11`, `Floor.claim_A12`, `Budget.paper_witness_kl` | Smoothing, good and bad regions, integrability on the support and the KL budget. |
| 1.8, 3.3 | `HermiteApproximation.projection_error_eq_tail_of_parseval`, `HermiteApproximation.weighted_projection_error_of_parseval`, `TensorApproximation.product_truncation_error` | Orthogonal projection, weighted tails and actual Gaussian expansions. |
| 1.9, 3.4, A.1, A.5 | `RotatedEnergy.weighted_hasSum`, `MatrixEnergy.claim_A1`, `MatrixEnergy.claim_A5` | Summability and the determinant formula for the unrotated Hermite series. The log identity uses its positive product representation. |
| 3.2 | `WellConditioned.relative_band`, `WellConditioned.whitening_norm_sq`, `WellConditioned.covariance_error_bound`, `GaussianApproximation.root_error_referenceCoordinates` | Change of coordinates, covariance and mean control. |
| 3.5, 3.6 | `HermiteParameters.covariance_log_factor_le`, `HermiteParameters.mean_factor_le`, `HermiteParameters.logWeightedEnergy_le` | Bounds proved eigenvalue by eigenvalue and summed. |
| 3.7 | `SquareRoot.normalized_square_density_certificate`, `Assembly.exists_psd_kl_witness` | Normalize a square and sum the rank-one blocks, allowing several components to share one reference. |
| 4.1, A.6–A.9 | `SharpMoment.lemma_A6`, `SharpKL.claim_A7_integral`, `SharpMoment.claim_A8`, `LogMixture.mixture_positive_log_sq_integral` | Physical covariance and mean bounds, the Gaussian log-ratio second moment and the mixture argument. |
| 4.3 | `ModelLipschitz.modelLoss_lipschitz`, `ModelConcentration.uniform_model_deviation` | Lipschitz control, finite nets and a uniform concentration theorem at the displayed sample threshold. |
| Optimization and TV | `ModelOptimization.empirical_optimization_accuracy`, `GaussianLearner.fit_kl_tv_failure`, `Distances.tv_le_of_kl_le_sq` | Convexity, projected subgradients, averaged iterate, fixed-list population loss and TV. |
| A.2–A.4 | `RotatedTilt.claim_A2`, `DetEnergy.claim_A3`, `MatrixEnergy.claim_A4` | Gaussian tilt in orthogonal coordinates, the squared normalizer and the matrix determinant evaluation. |
| B.1 | `UniformTrial.learned_sampler`, `BlockSampler.learned`, `BlockSampler.acceptance_formula`, `BlockSampler.weighted_cost`, `SamplingCost.block_work` | Both rejection procedures, exact law, expected proposals, and arithmetic bounds. See the sampling correction in the README. |
| B.2, B.3 | `Proposal.proposal_law`, `BlockSampler.proposal_law`, `HermiteEnvelope.proposition_B3`, `UniformTrial.coordinate_sampler`, `Wald.coordinate_cost`, `SamplingCost.coordinate_work` | Product coordinates, inverse whitening, Hermite envelope, and scalar rejection from a wider Gaussian. |
| C.1 | `IID.coverage_from_decoder`, `MainResults.IK.coverage`, `General.decoderRows_spec`, `General.total_from_decoder` | A single stand-alone decoder is repeated. The event covers all components simultaneously. No true label enters the decoder. |
| C.3, C.4 | `Paper.lemma_C3`, `SharpRelative.lemma_C4` | Relative spectral bounds, all-degree approximation, and both log-ratio norms with the K/4 coefficient. |
| D.1 | `WellIID.lemma_D1`, `WarmStart.standardPlan`, `WarmStart.Plan.warm_resources` | Mean and covariance list reduction, physical errors, clipped covariance band, list length and resources. |
| D.3 | `GaussianEven.linear_gaussian_certificate`, `Quadratic.bilinearHC`, `Quadratic.claim_D3_quadratic`, `Anchors.SOS.iff_finite_sum` | Linear and quadratic Gaussian moment certificates. The Gram-matrix formulation is related to finite sums of squares. |
| Empirical transfer and clipping in D | `Anchors.independent_empirical_certificate_failure`, `WarmStart.Population.failure`, `Whitening.fromMatrix_spec`, `Whitening.fromMatrix_measurable` | Concentration for the clean sample restricted by a random mask, symmetrization, spectral clipping and measurable canonical whitening. |

## Interpretation

The paper quotes Lemma 2.1 from prior work. It is not needed by either of these proofs. Propositions C.2 and D.2 are the external decoder contracts. Their accuracy, list size and cost guarantees enter as hypotheses. The construction of the list, contamination coupling, probability amplification, concentration and reduction from each list to the fitted density are proved in this project.

For Theorem 1.3, K is chosen to dominate the decoder exponents and inverse-weight requirement. Δ is its parameter-accuracy bound. For Theorem 1.5, h is the ceiling of log(4/w²) plus one, where w is the minimum weight lower bound. The condition number is κ = β/α. The exponent bounds are given by `General.exponent_le` and `WarmStart.Plan.wellExponent_le`. On the paper's range ε, δ < 1/2, these give the respective accuracy and confidence dependences after substituting the external decoder bounds. The constants used in the explicit ceil formulas are conservative.

The general solver is modeled by measurable whitenings rather than possibly invalid covariance candidates. The well-conditioned solver returns indexed candidates, so there is no measurability assumption on an arbitrary ordering of finite sets. Its covariance guesses are symmetrized and clipped inside the proved reduction. Exact real arithmetic, independent draws, the supplied decoder costs and the PSD projection budget are the computational conventions. Complexity inequalities for the specified cost expressions are separate from machine execution.
