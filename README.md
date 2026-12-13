# Learning Gaussian mixtures by PSD density fitting

This Lean 4 project formalizes the Gaussian estimation arguments in the supplied manuscript *Learning Gaussian Mixture Models using PSD Density Fitting*. It extends the earlier fixed-list project. Start with the last section of [Appendix.lean](Appendix.lean), named **Conclusions**. Importing `GMM` makes all results available.

| Result | Lean declaration |
|---|---|
| Theorem 1.3, general mixtures | `GMM.Paper.theorem_1_3` |
| Theorem 1.5, well-conditioned mixtures | `GMM.Paper.theorem_1_5` |
| Lemma C.1, independent repeated calls to the general decoder | `GMM.IID.coverage_from_decoder` |
| Lemma D.1, the two ordered decoders, anchors and clipping | `GMM.WellIID.lemma_D1` |
| TV guarantee alone, general and well-conditioned cases | `GMM.IID.fit_from_decoder`, `GMM.WellIID.fit_from_decoders` |
| PSD learner with a fixed reference list | `GMM.GaussianLearner.fit_kl_tv_failure` |
| Exact sampling for every fitted PSD density | `GMM.BlockSampler.sampler`, `GMM.BlockSampler.learned` |

## Reproduce

Use Elan with Lean **4.35.0**. The included manifest pins mathlib **v4.35.0**, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, and its dependencies. In the extracted folder run

```sh
lake exe cache get
./verify.sh
```

The first command requires network access on a machine without the dependencies. The script builds the library and checks the import and audit. The archive contains source files, the dependency lock, the verification transcript and checksums. It omits compiled files and the mathlib cache.

To inspect the actual hypotheses, use a separate Lean file containing

```lean
import GMM
#check GMM.Paper.theorem_1_3
#check GMM.Paper.theorem_1_5
#print GMM.IID.DecoderAt
#print GMM.Anchors.ListGuarantee
#print GMM.WellIID.BorelDecoder
#print GMM.SampleSplit.failureEvent
#print GMM.BlockSampler.Guarantee
#print GMM.Complexity.work
```

## What the statements mean

A finite nonempty coordinate type plays the role of dimension d. A Gaussian is represented by its mean μ and an invertible whitening map A. Its covariance is A⁻¹(A⁻¹)ᵀ. This parameterization covers arbitrary positive definite covariance matrices. Mixture weights are nonnegative, sum to one and have the specified positive lower bound. Total variation uses half of the integrated absolute difference.

The observations in both main probability statements have the mixture law. The first stage takes independent blocks, with fresh seeds for the general decoder or fresh uniform anchor indices for the well-conditioned reduction. The fitting stage uses a separate independent sample. The latent labels and arrays of clean component samples are introduced for the proof and disappear from the final law. The deterministic estimator is `GMM.SampleSplit.run`. The event bounded by δ is precisely that its TV distance exceeds ε. The sampler assertion holds for every realized data set.

## What is external

* **Proposition C.2.** A measurable ordered decoder at the chosen sample size, an independent seed law and the strong-contamination guarantee in `GMM.IID.DecoderAt`. Only the inlier distribution and the replacement budget constrain the adversarial coupling. The supplied decoder bounds give the polynomial dependence of K and Δ on inverse minimum weight.
* **Proposition D.2.** The guarantees in `GMM.Anchors.ListGuarantee` for two ordered decoders at unit moment scale, plus the ordinary Borel measurability of each output position. The input contains the observed array and the retained row set. The hidden inlier set and its center occur only in the guarantee. `GMM.WarmStart.standardPlan` instantiates all internal sizes and scales. It sets the Gaussian quadratic-certificate constant to 4.
* **Cost model.** T is an upper budget for one warm block. L is the multiplier for a dense PSD projection. Theorems bound explicit sample counts and the real-arithmetic expression `GMM.Complexity.work` under the displayed budgets. The code works with exact real numbers, mathematical projections and probability measures. It does not implement the two external solvers, a machine-level eigensolver, a random-bit generator or a bit-complexity analysis. Those are outside the checked arithmetic model.

No theorem assumes successful reference-list coverage in the two top-level reductions. The external results appear as ordinary function arguments and propositions, never as new Lean axioms.

## Sampling detail

The global rejection sampler in Appendix B of the manuscript uses Jm expected proposals. If a full density evaluation costs order J, multiplying these costs gives quadratic dependence on J. The project verifies the global sampler and also a conditional version for the advertised linear dependence. Here m is the number of Hermite features per reference.

Draw a block j with probability (1−γ) tr(Aⱼ) + γ/J. Draw the envelope for that block and accept using its normalized contribution to the fitted density. This needs exactly m proposals on average and one block for each ratio evaluation. The conditional weights, acceptance formula, almost-sure termination, output law and expectation are in `GMM.BlockSampler`. `GMM.Wald.expected` handles random per-trial costs even when the cost and acceptance depend on the same trial. `GMM.SamplingCost` gives the arithmetic estimates for Hermite recurrences and dense operations.

## Inspect the evidence

[Coverage](COVERAGE.md) matches the manuscript to the proofs and describes representation choices. [Index](INDEX.md) locates the individual sections. [Verification](VERIFICATION.txt) records the local Lean checks. [Audit.lean](Audit.lean) inspects axiom dependencies and fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. A proof using a placeholder would fail this check. Reading the statements remains necessary to compare their hypotheses to the paper.
