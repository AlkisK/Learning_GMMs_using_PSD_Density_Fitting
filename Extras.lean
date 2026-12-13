module

public import Core
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! ## HermiteEnvelope -/
/-!
# The squared-Hermite proposal bound (Appendix B, Proposition B.3)

Use the Gaussian likelihood ratio with mean `sqrt t * x` and variance `1-t`.
Its coefficient at degree `n` is `(sqrt t)^n * h_n(x)` by the Gaussian
Hermite recurrence. Parseval gives the diagonal Mehler identity without a
separate summation theorem. Taking `t=n/(n+1)` gives exactly the proposal
variance `2*n+1`. The proof also works for degree zero.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal

namespace GMM.HermiteEnvelope

open HermiteGaussian

/-- The Gaussian smoothing identity, first for unnormalized Hermites. -/
theorem smoothing_he (s x : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hvar : (v : ℝ) - 1 = -(s ^ 2)) (n : ℕ) :
    GaussianHermite.expectation (s * x) v (he n) = s ^ n * (he n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [he, GaussianHermite.expectation_X]
  | more n hn hn1 =>
    rw [GaussianHermite.expectation_he_succ_succ _ _ hv, hn, hn1, hvar]
    rw [show n + 2 = (n + 1) + 1 by omega, he_succ (n + 1), derivative_he_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    ring

theorem smoothing_normalizedHe (s x : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hvar : (v : ℝ) - 1 = -(s ^ 2)) (n : ℕ) :
    GaussianHermite.expectation (s * x) v (normalizedHe n) =
      s ^ n * (normalizedHe n).eval x := by
  rw [normalizedHe, GaussianHermite.expectation_C_mul, smoothing_he s x v hv hvar]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- Pointwise diagonal Mehler identity including convergence. -/
theorem diagonal_mehler (t x : ℝ) (ht : 0 ≤ t) (v : ℝ≥0)
    (hv : v ≠ 0) (hvar : (v : ℝ) = 1 - t) :
    HasSum (fun n : ℕ => t ^ n * ((normalizedHe n).eval x) ^ 2)
      (Real.exp (GaussianEnergy.logSquareFactor (Real.sqrt t * x) v)) := by
  have hv2 : (v : ℝ) < 2 := by linarith
  let f := GaussianHermite.scaledRatio 1 (Real.sqrt t * x) v
  let hf := GaussianHermite.scaledRatio_memLp 1 (Real.sqrt t * x) v hv hv2
  have hs := HermiteApproximation.hermite_parseval f hf
  unfold f at hs
  rw [GaussianHermite.integral_scaledRatio_sq _ _ _ hv hv2, one_pow, one_mul] at hs
  have hv' : (v : ℝ) - 1 = -(Real.sqrt t ^ 2) := by rw [Real.sq_sqrt ht]; linarith
  convert hs using 1
  funext n
  rw [GaussianHermite.coefficient_scaledRatio _ _ _ hv hf n,
    smoothing_normalizedHe _ _ _ hv hv', one_mul, mul_pow,
    ← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt ht]

/-- The generating-function bound after converting to Lebesgue densities. -/
theorem mehler_to_proposal (n : ℕ) (x : ℝ) (v : ℝ≥0)
    (hv : (v : ℝ) = 1 / ((n : ℝ) + 1)) :
    Real.exp (GaussianEnergy.logSquareFactor (Real.sqrt ((n : ℝ) / (n + 1)) * x) v)
      * phi x = ((n : ℝ) + 1) * gaussianPDFReal 0 (2 * (n : ℝ≥0) + 1) x := by
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hden' : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hvar : 2 * (n : ℝ≥0) + 1 ≠ 0 := by positivity
  have hphi := gaussianPDFReal_pos 0 1 x (by simp)
  have hgp := gaussianPDFReal_pos 0 (2 * (n : ℝ≥0) + 1) x hvar
  unfold phi
  apply Real.log_injOn_pos (mul_pos (Real.exp_pos _) hphi) (mul_pos hden hgp)
  rw [Real.log_mul (Real.exp_ne_zero _) hphi.ne', Real.log_exp,
    Real.log_mul hden.ne' hgp.ne', GaussianEnergy.log_pdf 0 1 (by simp) x,
    GaussianEnergy.log_pdf _ _ hvar x]
  unfold GaussianEnergy.logSquareFactor
  have hsub : 2 - (v : ℝ) = (2 * (n : ℝ) + 1) / (n + 1) := by
    rw [hv]
    field_simp; ring
  rw [hsub, hv, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div one_ne_zero hden.ne',
    Real.log_div hden'.ne' hden.ne', Real.log_one]
  field_simp; ring

/-- Uniform bound on the cost of undoing the geometric weight. -/
theorem undo_weight (n : ℕ) : (1 : ℝ) ≤ 3 * ((n : ℝ) / (n + 1)) ^ n := by
  by_cases hn : n = 0
  · subst n
    norm_num
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h : (((n : ℝ) + 1) / n) ^ n ≤ 3 := by
    calc
      _ ≤ Real.exp (1 / (n : ℝ)) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        rw [show ((n : ℝ) + 1) / n = 1 / (n : ℝ) + 1 by field_simp; ring]
        exact Real.add_one_le_exp _
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul, mul_one_div, div_self hnpos.ne']
      _ ≤ 3 := Real.exp_one_lt_three.le
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ ((n : ℝ) / (n + 1)) ^ n by positivity)
  rw [← mul_pow, show (((n : ℝ) + 1) / n) * ((n : ℝ) / (n + 1)) = 1 by field_simp, one_pow] at hh
  exact hh

/-- Proposition B.3, including degree zero. -/
theorem proposition_B3 (n : ℕ) (x : ℝ) :
    ((normalizedHe n).eval x) ^ 2 * phi x ≤
      3 * ((n : ℝ) + 1) * gaussianPDFReal 0 (2 * (n : ℝ≥0) + 1) x := by
  let v : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hv : (v : ℝ) = 1 / ((n : ℝ) + 1) := rfl
  have hv0 : v ≠ 0 := NNReal.coe_ne_zero.mp (by rw [hv]; positivity)
  have hvar : (v : ℝ) = 1 - (n : ℝ) / (n + 1) := by rw [hv]; field_simp; ring
  have hm := diagonal_mehler ((n : ℝ) / (n + 1)) x (by positivity) v hv0 hvar
  have hc := hm.summable.le_tsum n (by intros; positivity)
  rw [hm.tsum_eq] at hc
  have hp : 0 ≤ phi x := gaussianPDFReal_nonneg 0 1 x
  calc
    _ = 1 * (((normalizedHe n).eval x) ^ 2 * phi x) := (one_mul _).symm
    _ ≤ (3 * ((n : ℝ) / (n + 1)) ^ n) * (((normalizedHe n).eval x) ^ 2 * phi x) :=
      mul_le_mul_of_nonneg_right (undo_weight n) (by positivity)
    _ = 3 * ((((n : ℝ) / (n + 1)) ^ n * ((normalizedHe n).eval x) ^ 2) * phi x) := by ring
    _ ≤ 3 * (Real.exp (GaussianEnergy.logSquareFactor
        (Real.sqrt ((n : ℝ) / (n + 1)) * x) v) * phi x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hp) (by norm_num)
    _ = _ := by rw [mehler_to_proposal n x v hv, mul_assoc]

end GMM.HermiteEnvelope

end

/-! ## Proposal -/
/-!
# The squared-Hermite proposal distribution (Appendix B)

The construction chooses a reference and a total-degree index uniformly,
draws independent tilted scalar laws, and applies inverse whitening.
The inverse map and all normalization factors are explicit.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GMM.Proposal

open HermiteGaussian

/-- Scalar target in a coordinate of degree n. -/
def coordinate (n : ℕ) : Density (volume : Measure ℝ) where
  toFun x := phi x * (normalizedHe n).eval x * (normalizedHe n).eval x
  nonneg x := by
    rw [mul_assoc, ← sq]
    exact mul_nonneg (standardDensity.nonneg _) (sq_nonneg _)
  integrable := normalized_products_integrable n n
  mass_one := by simpa using normalized_products_integral n n

theorem coordinate_eq (n : ℕ) (x : ℝ) :
    coordinate n x = ((normalizedHe n).eval x)^2 * phi x := by
  simp only [coordinate]
  ring

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Joint Lebesgue density before inverse whitening. -/
def tensorDensity (a : ι → ℕ) : Density (volume : Measure (ι → ℝ)) where
  toFun x := ∏ i, coordinate (a i) (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (coordinate (a i)).nonneg _
  integrable := Integrable.fintype_prod fun i => (coordinate (a i)).integrable
  mass_one := by
    rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => coordinate (a i) x)]
    simp only [Density.mass_one, Finset.prod_const_one]

theorem tensorDensity_eq (a : ι → ℕ) (x : ι → ℝ) :
    tensorDensity a x = TensorHermite.standardDensity x * TensorHermite.tensor a x ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (TensorHermite.weighted_product_formula a a x).symm

/-- Conditional density given the selected reference and monomial. -/
def component (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) (a : ι → ℕ) :
    Density (volume : Measure (ι → ℝ)) :=
  AffineHermite.densityPullback (AffineHermite.whitening B m) (AffineHermite.jacobian B)
    (AffineHermite.jacobian_pos B) (AffineHermite.map_whitening B m) (tensorDensity a)

theorem component_eq (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) (a : ι → ℕ) (x : ι → ℝ) :
    component B m a x = AffineHermite.gaussianDensity B m x *
      TensorHermite.tensor a (AffineHermite.whitening B m x) ^ 2 := by
  simp only [component, AffineHermite.gaussianDensity, AffineHermite.densityPullback,
    tensorDensity_eq, mul_assoc]

/-- Each total-degree multi-index has the same probability. The degrees
of the individual coordinates need not be independent. -/
theorem envelope_eq [Nonempty J] (D : ℕ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ) (x : ι → ℝ) :
    (AffineHermite.references J D B m).envelopeDensity x =
      ((Fintype.card J : ℝ) * (Fintype.card (TensorHermite.Index ι D) : ℝ))⁻¹ *
        ∑ j, ∑ a : TensorHermite.Index ι D, component (B j) (m j) (TensorHermite.degrees a) x := by
  simp only [OrthonormalReferences.envelopeDensity, PSD.background_eq, Finset.mul_sum,
    component_eq, AffineHermite.references]

/-- Independence yields a product formula for test functions,
in particular for coordinate indicators of arbitrary measurable sets. -/
theorem independent_tests (a : ι → ℕ) (f : ι → ℝ → ℝ) :
    (∫ z, ∏ i, f i (z i) ∂(tensorDensity a).toMeasure) =
      ∏ i, ∫ t, f i t ∂(coordinate (a i)).toMeasure := by
  simp only [Density.integral_toMeasure, tensorDensity, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => coordinate (a i) t * f i t)

/-- Exact change of law through the inverse whitening map. -/
theorem inverse_whitening_integral
    (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) (a : ι → ℕ) (f : (ι → ℝ) → ℝ) :
    (∫ x, f x ∂(component B m a).toMeasure) =
      ∫ z, f ((AffineHermite.whitening B m).symm z) ∂(tensorDensity a).toMeasure := by
  rw [Density.integral_toMeasure, Density.integral_toMeasure]
  have h := AffineHermite.integral_scaled_pullback (AffineHermite.whitening B m)
    (AffineHermite.jacobian B) (AffineHermite.jacobian_pos B) (AffineHermite.map_whitening B m)
    (fun z => tensorDensity a z * f ((AffineHermite.whitening B m).symm z))
  simpa only [MeasurableEquiv.symm_apply_apply, component, AffineHermite.densityPullback,
    mul_assoc] using h

/-- Reading a probability on a measurable set as a real-valued integral. -/
theorem density_real_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p : Density μ) {s : Set X} (hs : MeasurableSet s) :
    p.toMeasure.real s = ∫ x in s, p x ∂μ := by
  rw [measureReal_def, Density.toMeasure, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal p.integrable.integrableOn
      (Filter.Eventually.of_forall p.nonneg)]
  exact ENNReal.toReal_ofReal (integral_nonneg p.nonneg)

theorem inverse_whitening_probability
    (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) (a : ι → ℕ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    (component B m a).toMeasure.real s =
      (tensorDensity a).toMeasure.real ((AffineHermite.whitening B m).symm ⁻¹' s) := by
  have hpre := (AffineHermite.whitening B m).symm.measurable hs
  rw [← integral_indicator_one hs, ← integral_indicator_one hpre]
  refine Eq.trans (inverse_whitening_integral B m a _) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  by_cases hz : (AffineHermite.whitening B m).symm z ∈ s <;> simp [hz]

/-- Appendix B.2 at the level of probabilities, including normalization
of the discrete uniform draws. -/
theorem proposal_law [Nonempty J] (D : ℕ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    (AffineHermite.references J D B m).envelopeDensity.toMeasure.real s =
      ((Fintype.card J : ℝ) * (Fintype.card (TensorHermite.Index ι D) : ℝ))⁻¹ *
        ∑ j, ∑ a : TensorHermite.Index ι D,
          (tensorDensity (TensorHermite.degrees a)).toMeasure.real
            ((AffineHermite.whitening (B j) (m j)).symm ⁻¹' s) := by
  simp_rw [← inverse_whitening_probability _ _ _ hs, density_real_apply _ hs, envelope_eq]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun a _ =>
      (component (B j) (m j) (TensorHermite.degrees a)).integrable.integrableOn
  · intro j _
    exact integrable_finsetSum _ fun a _ =>
      (component (B j) (m j) (TensorHermite.degrees a)).integrable.integrableOn

/-- The wider Gaussian in Proposition B.3. -/
def wide (n : ℕ) : Density (volume : Measure ℝ) where
  toFun := gaussianPDFReal 0 (2 * (n : ℝ≥0) + 1)
  nonneg := gaussianPDFReal_nonneg _ _
  integrable := integrable_gaussianPDFReal _ _
  mass_one := integral_gaussianPDFReal_eq_one _ (by positivity)

/-- Each coordinate can be obtained by a rejection step with the wider
Gaussian. The accepted submeasure and the acceptance probability are exact. -/
theorem coordinate_rejection (n : ℕ) :
    (∀ x, 0 ≤ Rejection.acceptance (coordinate n) (wide n) (3 * ((n : ℝ) + 1)) x ∧
      Rejection.acceptance (coordinate n) (wide n) (3 * ((n : ℝ) + 1)) x ≤ 1) ∧
    ENNReal.ofReal (3 * ((n : ℝ) + 1)) •
        Rejection.acceptedMeasure (coordinate n) (wide n) (3 * ((n : ℝ) + 1)) =
      (coordinate n).toMeasure ∧
    (Rejection.acceptedMeasure (coordinate n) (wide n) (3 * ((n : ℝ) + 1))).real Set.univ =
      (3 * ((n : ℝ) + 1))⁻¹ := by
  have hM : 0 < 3 * ((n : ℝ) + 1) := by positivity
  have hb (x : ℝ) : 0 < wide n x :=
    gaussianPDFReal_pos 0 (2 * (n : ℝ≥0) + 1) x (by positivity)
  have hdom (x : ℝ) : coordinate n x ≤ 3 * ((n : ℝ) + 1) * wide n x := by
    rw [coordinate_eq]
    exact HermiteEnvelope.proposition_B3 n x
  exact ⟨Rejection.acceptance_bounds _ _ hM hb hdom,
    Rejection.normalized_acceptedMeasure _ _ hM hb, Rejection.acceptance_probability _ _ hM hb⟩

/-- Independent trials with the coordinate success probability have
this exact expected cost in number of proposals, including the final draw. -/
theorem coordinate_expected_proposals (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (success : ℕ → Set Ω) (hs : ∀ i, MeasurableSet (success i))
    (hi : iIndepSet success P)
    (hp : ∀ i, P (success i) =
      Rejection.acceptedMeasure (coordinate n) (wide n) (3 * ((n : ℝ) + 1)) Set.univ) :
    (∫ ω, (RejectionProcess.firstSuccessIndex success ω : ℝ) + 1 ∂P) =
      3 * ((n : ℝ) + 1) := by
  have hM : 1 ≤ 3 * ((n : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ n by positivity]
  apply RejectionProcess.firstSuccessIndex_expected_proposals P success hs hi _ hM
  intro i
  have hb (x : ℝ) : 0 < wide n x :=
    gaussianPDFReal_pos 0 (2 * (n : ℝ≥0) + 1) x (by positivity)
  rw [hp i, Rejection.acceptedMeasure_eq _ _ (lt_of_lt_of_le zero_lt_one hM) hb]
  simp

/-- A total-degree index bounds the sum of the mean trial counts. -/
theorem total_coordinate_proposals {D : ℕ} (a : TensorHermite.Index ι D) :
    (∑ i, 3 * ((TensorHermite.degrees a i : ℝ) + 1)) ≤
      3 * ((D : ℝ) + (Fintype.card ι : ℝ)) := by
  have hd : (∑ i, (TensorHermite.degrees a i : ℝ)) ≤ (D : ℝ) := by
    exact_mod_cast TensorHermite.total_degree_le a
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- Appendix B.1 for the actual output of the Gaussian learner. This result
holds for every fixed data vector, independently of its estimation error. -/
theorem learned_rejection [Nonempty J] [DecidableEq J] [DecidableEq ι] (D : ℕ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ} (sample : Fin s → ι → ℝ) (T : ℕ) :
    let b := (AffineHermite.references J D B m).envelopeDensity
    let q := GaussianLearner.learnedDensity B m D ε hε hε1 sample T
    let M := (Fintype.card J : ℝ) * (Fintype.card (TensorHermite.Index ι D) : ℝ)
    (∀ x, 0 ≤ Rejection.acceptance q b M x ∧ Rejection.acceptance q b M x ≤ 1) ∧
      ENNReal.ofReal M • Rejection.acceptedMeasure q b M = q.toMeasure ∧
      (Rejection.acceptedMeasure q b M).real Set.univ = 1 / M := by
  let R := AffineHermite.references J D B m
  have href (j : J) (x : ι → ℝ) : 0 < R.reference j x :=
    AffineHermite.gaussianDensity_pos (B j) (m j) x
  exact ⟨ModelRejection.learned_acceptance_bounds R ε hε hε1 sample T href,
    ModelRejection.learned_normalized_acceptedMeasure R ε hε hε1 sample T href,
    ModelRejection.learned_acceptance_probability R ε hε hε1 sample T href⟩

end GMM.Proposal

end

/-! ## ListReduction -/
/-!
# Probability and list bookkeeping for the two warm starts

The estimator is called on unlabeled data. Labels in the proof only certify
inlier counts. Each block produces a single list shared by all components.
The input from a list-decodable theorem is a *one-block*, *one-component*
guarantee under its own inlier hypothesis.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace GMM.ListReduction

variable {Ω I J X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A sufficient number of repetitions in Appendix C. -/
def repetitions (k : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (k / δ) / Real.log 50)

theorem repetitions_sufficient {k s : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    (hs : Real.log (k / δ) / Real.log 50 ≤ s) :
    (k : ℝ) * (1 / 50 : ℝ) ^ s ≤ δ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log 50 := Real.log_pos (by norm_num)
  have hx := Real.exp_le_exp.mpr ((div_le_iff₀ hlog).mp hs)
  rw [Real.exp_log (by positivity : 0 < (k:ℝ)/δ), Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 50)] at hx
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 50 ^ s)).mpr (by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hx)

/-- Exact cardinality accounting for the concatenated lists, including duplicates. -/
theorem listSize (s : ℕ) (J : Type*) [Fintype J] :
    Fintype.card (Fin s × J) = s * Fintype.card J := by simp

omit [IsProbabilityMeasure P] in
/-- The exponent in the bound is the number of fresh blocks, not the number of components. -/
theorem all_fail_le {s : ℕ} (E : Fin s → Set Ω) (hind : iIndepSet E P)
    {p : ℝ} (hle : ∀ t, P.real (E t) ≤ p) :
    P.real (⋂ t, E t) ≤ p ^ s := by
  have hgen : ∀ t ∈ (Finset.univ : Finset (Fin s)),
      MeasurableSet[MeasurableSpace.generateFrom {E t}] (E t) := by
    intro t _
    exact MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
  have h := (iIndepSet_iff E P).mp hind _ hgen
  rw [measureReal_def]
  have heq : (⋂ t ∈ (Finset.univ : Finset (Fin s)), E t) = ⋂ t, E t := by
    ext ω
    simp
  rw [heq] at h
  rw [h, ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _t : Fin s, p := Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
      (fun t _ => hle t)
    _ = _ := by simp

omit [IsProbabilityMeasure P] in
/-- Amplification and a union bound. A witness for a component is a block
index and an index within that block's list. -/
theorem amplify [Fintype I] [Nonempty I] {s : ℕ} (L : Fin s → Ω → J → X)
    (good : I → X → Prop)
    (hind : ∀ i, iIndepSet (fun t => {ω | ¬∃ j, good i (L t ω j)}) P)
    (hone : ∀ i t, P.real {ω | ¬∃ j, good i (L t ω j)} ≤ 1/50)
    {δ : ℝ} (hδ : 0 < δ) (hs : Real.log (Fintype.card I / δ) / Real.log 50 ≤ s) :
    P.real {ω | ¬∀ i, ∃ j : Fin s × J, good i (L j.1 ω j.2)} ≤ δ := by
  classical
  let E (i : I) (t : Fin s) := {ω | ¬∃ j, good i (L t ω j)}
  have heq : {ω | ¬∀ i, ∃ j : Fin s × J, good i (L j.1 ω j.2)} =
      ⋃ i, ⋂ t, E i t := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, not_forall]
    apply exists_congr
    intro i
    constructor
    · intro h t ht
      obtain ⟨j,hj⟩ := ht
      exact h ⟨(t,j),hj⟩
    · rintro h ⟨⟨t,j⟩,hj⟩
      exact h t ⟨j,hj⟩
  rw [heq]
  calc
    _ ≤ ∑ i, P.real (⋂ t, E i t) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, (1 / 50 : ℝ)^s :=
      Finset.sum_le_sum fun i _ => all_fail_le (E i) (hind i) (hone i)
    _ = (Fintype.card I : ℝ) * (1 / 50 : ℝ) ^ s := by simp
    _ ≤ δ := repetitions_sufficient Fintype.card_pos hδ hs

/-- Forming all candidate mean/covariance pairs makes the two lists composable
even when found on different blocks, without knowing any matching. -/
theorem product_coverage {K Y : Type*} (U : Ω → J → X) (V : Ω → K → Y)
    (M : I → X → Prop) (Q : I → Y → Prop) {δ₁ δ₂ : ℝ}
    (hU : P.real {ω | ¬∀ i, ∃ j, M i (U ω j)} ≤ δ₁)
    (hV : P.real {ω | ¬∀ i, ∃ j, Q i (V ω j)} ≤ δ₂) :
    P.real {ω | ¬∀ i, ∃ z : J × K, M i (U ω z.1) ∧ Q i (V ω z.2)} ≤ δ₁ + δ₂ := by
  have hsub : {ω | ¬∀ i, ∃ z : J × K, M i (U ω z.1) ∧ Q i (V ω z.2)} ⊆
      {ω | ¬∀ i, ∃ j, M i (U ω j)} ∪ {ω | ¬∀ i, ∃ j, Q i (V ω j)} := by
    intro ω h
    by_contra hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hbad
    apply h
    intro i
    obtain ⟨j,hj⟩ := hbad.1 i
    obtain ⟨k,hk⟩ := hbad.2 i
    exact ⟨(j,k),hj,hk⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hU hV))

omit [IsProbabilityMeasure P] in
/-- Probability of the useful pairs in Appendix D, for independent labels. -/
theorem pair_mass {A B : Set Ω} (hind : IndepSet A B P)
    {w : ℝ} (hA : P.real A = w) (hB : P.real B = w) :
    P.real (A ∩ B) = w ^ 2 := by
  rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul]
  change P.real A * P.real B = _
  rw [hA,hB,sq]

/-- A full-size clean batch for component i is partially overwritten by the
observations assigned to other components. The program never reads labels. -/
def observe {m : ℕ} (label : Fin m → I) (draw : Fin m → I → X) (t : Fin m) : X :=
  draw t (label t)

theorem replacements_le {m : ℕ} (label : Fin m → I) (draw : Fin m → I → X)
    (i : I) [DecidableEq I] [DecidableEq X] (a : ℝ)
    (h : a * m ≤ ((Finset.univ.filter fun t => label t = i).card : ℝ)) :
    ((Finset.univ.filter fun t => observe label draw t ≠ draw t i).card : ℝ) ≤
      (1 - a) * m := by
  have hsub : (Finset.univ.filter fun t => observe label draw t ≠ draw t i) ⊆
      (Finset.univ.filter fun t => ¬label t = i) := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro he
    exact (Finset.mem_filter.mp ht).2 (by simp [observe,he])
  have hcard := (Finset.card_le_card hsub)
  have heq := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => label t = i)
  simp only [Finset.card_univ, Fintype.card_fin] at heq
  have hn : ((Finset.univ.filter fun t => observe label draw t ≠ draw t i).card : ℝ) +
      ((Finset.univ.filter fun t => label t = i).card : ℝ) ≤ m := by
    exact_mod_cast (show (Finset.univ.filter fun t => observe label draw t ≠ draw t i).card +
      (Finset.univ.filter fun t => label t = i).card ≤ m by omega)
  linarith

/-- The observed draw has exactly the mixture probabilities. Independence
is needed between each label event and the corresponding component draw
event. No independence between the components is needed. -/
theorem observed_mass [Fintype I] (label : Ω → I) (draw : I → Ω → X)
    (w : I → ℝ) (hlabel : ∀ i, MeasurableSet {ω | label ω = i})
    (hprob : ∀ i, P.real {ω | label ω = i} = w i) (S : Set X)
    (hdraw : ∀ i, MeasurableSet {ω | draw i ω ∈ S})
    (hind : ∀ i, IndepSet {ω | label ω = i} {ω | draw i ω ∈ S} P) :
    P.real {ω | draw (label ω) ω ∈ S} =
      ∑ i, w i * P.real {ω | draw i ω ∈ S} := by
  classical
  let A (i : I) := {ω | label ω = i} ∩ {ω | draw i ω ∈ S}
  have hA (i : I) : MeasurableSet (A i) := (hlabel i).inter (hdraw i)
  have he : {ω | draw (label ω) ω ∈ S} = ⋃ i, A i := by
    ext ω
    simp [A]
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    have hi : label ω = i := h₁.1
    have hj : label ω = j := h₂.1
    exact hij (hi.symm.trans hj)
  rw [he, measureReal_def, measure_iUnion hd hA, tsum_fintype,
    ENNReal.toReal_sum (fun i _ => measure_ne_top P (A i))]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [A]
  rw [(hind i).measure_inter_eq_mul, ENNReal.toReal_mul]
  change P.real {ω | label ω = i} * P.real {ω | draw i ω ∈ S} = _
  rw [hprob]

omit [IsProbabilityMeasure P] in
/-- Independent input blocks remain independent after the common,
measurable readout that keeps only the chosen observation. -/
theorem observed_independent {m : ℕ} {D : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (block : Fin m → Ω → D) (label : D → I) (draw : I → D → X)
    (hind : iIndepFun block P)
    (hread : Measurable (fun d => draw (label d) d)) :
    iIndepFun (fun t ω => draw (label (block t ω)) (block t ω)) P :=
  hind.comp (fun _ d => draw (label d) d) (fun _ => hread)

/-- Transfer an external strong-contamination guarantee to the event of
enough retained rows. For analysis only, revert to the clean sample on
count failure. The altered sample depends on data, not the algorithm's
private randomness. The actual learner uses the original unlabeled input. -/
theorem from_strong_contamination {m : ℕ} {Y D : Type*} [DecidableEq Y]
    (data : Ω → D) (clean observed : D → Fin m → Y) (valid : Set D)
    (budget : ℝ) (hbudget : 0 ≤ budget)
    (run : Ω → (Fin m → Y) → J → X) (good : X → Prop)
    (hkeep : ∀ d ∈ valid,
      ((Finset.univ.filter fun t => observed d t ≠ clean d t).card : ℝ) ≤ budget)
    (horacle : ∀ y : D → Fin m → Y,
      (∀ d, ((Finset.univ.filter fun t => y d t ≠ clean d t).card : ℝ) ≤ budget) →
      P.real {ω | ¬ ∃ j, good (run ω (y (data ω)) j)} ≤ 1/100) :
    P.real ({ω | ¬ ∃ j, good (run ω (observed (data ω)) j)} ∩ {ω | data ω ∈ valid}) ≤
      1/100 := by
  classical
  let y (d : D) := if d ∈ valid then observed d else clean d
  have hy : ∀ d, ((Finset.univ.filter fun t => y d t ≠ clean d t).card : ℝ) ≤ budget := by
    intro d
    by_cases h : d ∈ valid
    · simpa only [y, ite_eq_left h] using hkeep d h
    · simpa [y, h] using hbudget
  refine (measureReal_mono ?_).trans (horacle y hy)
  rintro ω ⟨h,hv⟩
  change data ω ∈ valid at hv
  simpa only [Set.mem_ofPred_eq, y, ite_eq_left hv] using h

/-- Number of retained observations, expressed as a real for probability bounds. -/
def count {m : ℕ} (E : Fin m → Set Ω) (ω : Ω) : ℝ :=
  ∑ t, (E t).indicator (fun _ => (1:ℝ)) ω

omit [MeasurableSpace Ω] in
/-- Equality between the real count and the number of retained positions
in the finite clean-sample coupling. -/
theorem count_eq_card {m : ℕ} (E : Fin m → Set Ω) (ω : Ω)
    [DecidablePred (fun t => ω ∈ E t)] :
    count E ω = ((Finset.univ.filter fun t => ω ∈ E t).card : ℝ) := by
  have he : count E ω = ∑ t, if ω ∈ E t then (1:ℝ) else 0 := by
    unfold count
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : ω ∈ E t <;> simp [h]
  rw [he, ← Finset.sum_filter]
  simp

/-- An elementary alternative to the multiplicative Chernoff step, using
the paper's finite Hoeffding argument. The needed extra sample term is
quadratic in the inverse minimum weight, within the stated polynomial. -/
theorem count_below_half {m : ℕ} (hm : 0 < m) (E : Fin m → Set Ω)
    (hmeas : ∀ t, MeasurableSet (E t))
    (hind : iIndepFun (fun t => (E t).indicator (fun _ => (1:ℝ))) P)
    {w : ℝ} (hw : 0 < w) (hlaw : ∀ t, w ≤ P.real (E t)) :
    P.real {ω | count E ω < w/2 * m} ≤ 2 * Real.exp (-(m:ℝ)*w^2/2) := by
  let Y (t : Fin m) := (E t).indicator (fun _ => (1:ℝ))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hY : ∀ t, AEMeasurable (Y t) P :=
    fun t => (measurable_const.indicator (hmeas t)).aemeasurable
  have hbound : ∀ t, ∀ᵐ ω ∂P, Y t ω ∈ Set.Icc 0 1 := by
    intro t
    apply ae_of_all
    intro ω
    by_cases h : ω ∈ E t <;> simp [Y,h]
  have hpop : w ≤ Concentration.populationMean Y P := by
    unfold Concentration.populationMean
    rw [le_div_iff₀ hm']
    calc
      w * (m : ℝ) = ∑ _t : Fin m, w := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (by
        intro t _
        change w ≤ ∫ ω, (E t).indicator (1 : Ω → ℝ) ω ∂P
        rw [integral_indicator_one (hmeas t)]
        exact hlaw t)
  have hsub : {ω | count E ω < w/2 * m} ⊆
      {ω | w/2 ≤ |Concentration.empiricalMean Y ω - Concentration.populationMean Y P|} := by
    intro ω h
    have he : Concentration.empiricalMean Y ω < w/2 := (div_lt_iff₀ hm').mpr h
    exact (show w/2 ≤ -(Concentration.empiricalMean Y ω -
      Concentration.populationMean Y P) by linarith).trans (neg_le_abs _)
  have ht := Concentration.hoeffding_empiricalMean hm Y hind hY zero_lt_one
    hbound (show 0 ≤ w/2 by positivity)
  have hexp : -2 * (m:ℝ) * (w/2)^2 / (1 - 0)^2 = -(m:ℝ)*w^2/2 := by ring
  rw [hexp] at ht
  exact (measureReal_mono hsub).trans ht

/-- Single-call reduction. Conditional failure at most 0.01 on the
inlier event implies the joint-event upper bound used below. -/
theorem one_block {m : ℕ} (hm : 0 < m) (E : Fin m → Set Ω)
    (hmeas : ∀ t, MeasurableSet (E t))
    (hind : iIndepFun (fun t => (E t).indicator (fun _ => (1:ℝ))) P)
    {w : ℝ} (hw : 0 < w) (hlaw : ∀ t, w ≤ P.real (E t))
    (miss : Set Ω) (hsize : 2 * Real.log 200 / w^2 ≤ m)
    (horacle : P.real (miss ∩ {ω | w/2*m ≤ count E ω}) ≤ 1/100) :
    P.real miss ≤ 1/50 := by
  have hbound := (div_le_iff₀ (sq_pos_of_pos hw)).mp hsize
  have htail := count_below_half hm E hmeas hind hw hlaw
  have hs : Real.exp (-(m:ℝ)*w^2/2) ≤ 1/200 := by
    calc
      _ ≤ Real.exp (-Real.log 200) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 200)]; norm_num
  have hsub : miss ⊆ {ω | count E ω < w/2*m} ∪ (miss ∩ {ω | w/2*m ≤ count E ω}) := by
    intro ω h
    rcases lt_or_ge (count E ω) (w/2*m) with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr ⟨h,hge⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- The sole estimation hypothesis is the failure bound of a single
list-decodable call intersected with the valid inlier event, separately
for each component. It is unnecessary to allocate one call per label. -/
theorem from_single_calls [Fintype I] [Nonempty I] {m s : ℕ} (hm : 0 < m)
    (L : Fin s → Ω → J → X) (good : I → X → Prop)
    (E : I → Fin s → Fin m → Set Ω)
    (hmeas : ∀ i b t, MeasurableSet (E i b t))
    (hind : ∀ i b, iIndepFun (fun t => (E i b t).indicator (fun _ => (1:ℝ))) P)
    {w : ℝ} (hw : 0 < w) (hlaw : ∀ i b t, w ≤ P.real (E i b t))
    (hsize : 2 * Real.log 200 / w^2 ≤ m)
    (horacle : ∀ i b, P.real ({ω | ¬∃ j, good i (L b ω j)} ∩
      {ω | w/2*m ≤ count (E i b) ω}) ≤ 1/100)
    (hblocks : ∀ i, iIndepSet (fun t => {ω | ¬∃ j, good i (L t ω j)}) P)
    {δ : ℝ} (hδ : 0 < δ) (hs : Real.log (Fintype.card I / δ) / Real.log 50 ≤ s) :
    P.real {ω | ¬∀ i, ∃ j : Fin s × J, good i (L j.1 ω j.2)} ≤ δ := by
  refine amplify L good hblocks ?_ hδ hs
  intro i b
  exact one_block hm (E i b) (hmeas i b) (hind i b) hw (hlaw i b) _ hsize (horacle i b)

end GMM.ListReduction

end

/-! ## Anchors -/
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GMM.Anchors

/-!
The deterministic steps in Appendix D around the external list decoder.
A certificate is a polynomial sum of squares in the direction variables.
All finite subsets are indexed by the original sample indices, including after pruning.
-/

open MvPolynomial
variable {ι U : Type*} [Fintype ι]

/-- An inductive presentation of the sum-of-squares cone. Each constructor
preserves the property of being a finite sum of polynomial squares. -/
inductive SOS : MvPolynomial ι ℝ → Prop where
  | sq (p : MvPolynomial ι ℝ) : SOS (p ^ 2)
  | const {c : ℝ} (h : 0 ≤ c) : SOS (C c)
  | add {p q} : SOS p → SOS q → SOS (p + q)
  | mul {p q} : SOS p → SOS q → SOS (p * q)

omit [Fintype ι] in
theorem SOS.nonneg {p : MvPolynomial ι ℝ} (hp : SOS p) (v : ι → ℝ) :
    0 ≤ eval v p := by
  induction hp with
  | sq p => rw [map_pow]; exact sq_nonneg _
  | const h => simpa using h
  | add _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
  | mul _ _ ha hb => rw [map_mul]; exact mul_nonneg ha hb

omit [Fintype ι] in
theorem SOS.sum {f : U → MvPolynomial ι ℝ} (s : Finset U)
    (hf : ∀ i, SOS (f i)) : SOS (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (SOS.const (ι := ι) (le_refl (0 : ℝ)))
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (hf a).add ih

omit [Fintype ι] in
theorem SOS.pow {p : MvPolynomial ι ℝ} (hp : SOS p) (h : ℕ) : SOS (p ^ h) := by
  induction h with
  | zero => simpa using (SOS.const (ι := ι) (zero_le_one : (0 : ℝ) ≤ 1))
  | succ h ih => rw [pow_succ]; exact ih.mul hp

abbrev V (ι : Type*) := EuclideanSpace ℝ ι

def direction (x : V ι) : MvPolynomial ι ℝ := ∑ i, C (x i) * X i

def radiusPoly (ι : Type*) [Fintype ι] : MvPolynomial ι ℝ := ∑ i : ι, X i ^ 2

def moment (x : U → V ι) (μ : V ι) (s : Finset U) (h : ℕ) : MvPolynomial ι ℝ :=
  ∑ i ∈ s, direction (x i - μ) ^ (2 * h)

/-- The normalized moment condition of Proposition D.2, with denominators cleared. -/
def Certified (x : U → V ι) (μ : V ι) (s : Finset U) (B : ℝ) (h : ℕ) : Prop :=
  SOS (C (s.card * B ^ (2*h) : ℝ) * (radiusPoly ι) ^ h - moment x μ s h)

theorem moment_sos (x : U → V ι) (μ : V ι) (s : Finset U) (h : ℕ) :
    SOS (moment x μ s h) := by
  unfold moment
  apply SOS.sum
  intro i
  rw [pow_mul]
  exact (SOS.sq _).pow h

theorem Certified.restrict {x : U → V ι} {μ : V ι} {s t : Finset U} {B D : ℝ} {h : ℕ}
    (hc : Certified x μ s B h) (ht : t ⊆ s)
    (hsize : (s.card : ℝ)*B^(2*h) ≤ (t.card : ℝ)*D^(2*h)) :
    Certified x μ t D h := by
  classical
  have hr : SOS ((radiusPoly ι)^h) := by
    apply SOS.pow
    unfold radiusPoly
    exact SOS.sum _ (fun i => SOS.sq (X i))
  have hm : moment x μ (s \ t) h + moment x μ t h = moment x μ s h :=
    Finset.sum_sdiff ht
  unfold Certified at hc ⊢
  have hh := (hc.add (moment_sos x μ (s \ t) h)).add
    ((SOS.const (sub_nonneg.mpr hsize)).mul hr)
  rw [map_sub, ← hm] at hh
  convert hh using 1
  ring

def standardize (a : V ι) (B : ℝ) (y : V ι) : V ι := B⁻¹ • (y - a)
def restore (a : V ι) (B : ℝ) (y : V ι) : V ι := a + B • y

theorem direction_smul (c : ℝ) (z : V ι) :
    direction (c • z) = C c * direction z := by
  unfold direction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_assoc]

theorem Certified.standard {x : U → V ι} {μ : V ι} {s : Finset U} {B : ℝ} {h : ℕ}
    (hc : Certified x μ s B h) (a : V ι) (hB : 0 < B) :
    Certified (standardize a B ∘ x) (standardize a B μ) s 1 h := by
  have hm : moment (standardize a B ∘ x) (standardize a B μ) s h =
      C ((B⁻¹)^(2*h)) * moment x μ s h := by
    unfold moment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, standardize, ← smul_sub, sub_sub_sub_cancel_right,
      direction_smul, mul_pow, map_pow]
  unfold Certified at hc ⊢
  rw [hm, one_pow, mul_one]
  have he : (B⁻¹)^(2*h) * ((s.card : ℝ)*B^(2*h)) = s.card := by
    rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hB.ne', one_pow, mul_one]
  have hp := (SOS.const (show 0 ≤ (B⁻¹)^(2*h) by positivity)).mul hc
  rw [mul_sub, ← mul_assoc, ← map_mul, he] at hp
  exact hp

/-- A scalar supporting-line inequality for the natural-power function. -/
theorem tangent {y : ℝ} (hy : 0 ≤ y) (h : ℕ) : 1 + h * (y - 1) ≤ y^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hy,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sq_nonneg (y-1))]

theorem average_le_one {s : Finset U} {y : U → ℝ} {h : ℕ} (hh : 0 < h)
    (hy : ∀ i, 0 ≤ y i) (hs : ∑ i ∈ s, (y i)^h ≤ s.card) :
    ∑ i ∈ s, y i ≤ s.card := by
  have hl := (Finset.sum_le_sum (s := s) fun i _ => tangent (hy i) h).trans hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hl
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hl
  exact le_of_mul_le_mul_left (by linarith : (h : ℝ) * (∑ i ∈ s, y i) ≤ h * (s.card : ℝ))
    (by exact_mod_cast hh : (0 : ℝ) < h)

theorem Certified.coordinate {x : U → V ι} {μ : V ι} {s : Finset U} {h : ℕ}
    (hc : Certified x μ s 1 h) (hh : 0 < h) (j : ι) :
    ∑ i ∈ s, ((x i - μ) j)^2 ≤ (s.card : ℝ) := by
  classical
  let v : ι → ℝ := fun k => if k = j then 1 else 0
  have hv : eval v (radiusPoly ι) = 1 := by
    simp [radiusPoly, v]
  have he (z : V ι) : eval v (direction z) = z j := by
    simp [direction, v, mul_ite]
  unfold Certified at hc
  have hl := hc.nonneg v
  simp only [map_sub, map_mul, map_pow, hv, one_pow, mul_one, eval_C] at hl
  apply average_le_one (y := fun i => ((x i - μ) j)^2) hh (fun _ => sq_nonneg _)
  unfold moment at hl
  simpa only [map_sum, map_pow, he, pow_mul] using (sub_nonneg.mp hl)

theorem Certified.norm_sq_sum {x : U → V ι} {μ : V ι} {s : Finset U} {B : ℝ} {h : ℕ}
    (hc : Certified x μ s B h) (hh : 0 < h) (hB : 0 < B) :
    ∑ i ∈ s, ‖x i - μ‖^2 ≤ s.card * (Fintype.card ι : ℝ) * B^2 := by
  have hm := hc.standard μ hB
  have hl := Finset.sum_le_sum (s := Finset.univ) fun j _ => hm.coordinate hh j
  rw [Finset.sum_comm] at hl
  have he (i : U) :
      ∑ j : ι, (((standardize μ B ∘ x) i - standardize μ B μ) j)^2 =
      (B⁻¹)^2 * ‖x i - μ‖^2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    simp [standardize, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hB]
  simp only [he, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at hl
  convert hl using 1
  ring

def radius (ι : Type*) [Fintype ι] (B : ℝ) := 2 * B * Real.sqrt (Fintype.card ι : ℝ)

def near (x : U → V ι) (μ : V ι) (s : Finset U) (B : ℝ) : Finset U :=
  s.filter fun i => ‖x i - μ‖ ≤ radius ι B

/-- At least three quarters of the certified subset are possible anchors. -/
theorem Certified.anchor_count [Nonempty ι] {x : U → V ι} {μ : V ι} {s : Finset U}
    {B : ℝ} {h : ℕ} (hc : Certified x μ s B h) (hh : 0 < h) (hB : 0 < B) :
    3 * s.card ≤ 4 * (near x μ s B).card := by
  classical
  let t := near x μ s B
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hlo : ∑ _i ∈ s \ t, (radius ι B)^2 ≤ ∑ i ∈ s \ t, ‖x i - μ‖^2 := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
    have hlt : radius ι B < ‖x i - μ‖ := by
      by_contra! hle
      exact hit (Finset.mem_filter.mpr ⟨his, hle⟩)
    exact pow_le_pow_left₀ (by unfold radius; positivity) hlt.le _
  have hhi := Finset.sum_le_sum_of_subset_of_nonneg
    (show s \ t ⊆ s from Finset.sdiff_subset) (fun i _ _ => sq_nonneg ‖x i - μ‖)
  have hl := hlo.trans (hhi.trans (hc.norm_sq_sum hh hB))
  rw [Finset.sum_const, nsmul_eq_mul, radius, mul_pow, Real.sq_sqrt (by positivity)] at hl
  have hcard : 4 * (s \ t).card ≤ s.card := by
    have h : 4 * ((s \ t).card : ℝ) ≤ s.card := by
      apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card ι : ℝ)*B^2 by positivity)
      linarith
    exact_mod_cast h
  have := Finset.card_sdiff_add_card_eq_card ht
  change 3 * s.card ≤ 4 * t.card
  omega

theorem scale_bound {α : ℝ} {h : ℕ} (ha : 0 < α) (hh : 0 < h)
    (hl : Real.log (1/α) ≤ h) :
    (1/α) ^ ((1:ℝ)/(h:ℝ)) ≤ Real.exp 1 := by
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, ← mul_div_assoc, mul_one]
  exact (div_le_iff₀ (by positivity : 0 < (h:ℝ))).mpr (by simpa only [one_mul] using hl)

/-- The only non-proved ingredient in the deterministic anchored reduction.
This interface represents the external Proposition D.2 on data rescaled to unit
moment bound. The decoder has access to the observed indices, fraction, sample
and radius, and has no argument for a hidden subset or its center. -/
def ListGuarantee (decode : (U → V ι) → Finset U → ℝ → ℝ → Finset (V ι))
    (h : ℕ) (K : ℝ) : Prop :=
  ∀ (z : U → V ι) (r : Finset U) (α R : ℝ), 0 < α → α ≤ 1 → 0 ≤ R →
    ((decode z r α R).card : ℝ) ≤ 4/α ∧
    ∀ (m : V ι) (t : Finset U), t.Nonempty → t ⊆ r → α * r.card ≤ t.card →
      ‖m‖ ≤ R → Certified z m t 1 h →
      ∃ u ∈ decode z r α R, ‖u - m‖ ≤ K * (1/α)^((1:ℝ)/(h:ℝ))

section Decode
variable [Fintype U] [Nonempty ι]
variable {decode : (U → V ι) → Finset U → ℝ → ℝ → Finset (V ι)}
variable {x : U → V ι} {μ : V ι} {s : Finset U} {h : ℕ} {K B α : ℝ}

def retained (x : U → V ι) (a : V ι) (B : ℝ) : Finset U :=
  Finset.univ.filter fun i => ‖x i - a‖ ≤ 2 * radius ι B

omit [Nonempty ι] in
theorem near_retained {a : V ι} (ha : ‖a - μ‖ ≤ radius ι B) :
    near x μ s B ⊆ retained x a B := by
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hi' := (Finset.mem_filter.mp hi).2
  calc
    ‖x i - a‖ ≤ ‖x i - μ‖ + ‖μ - a‖ := by
      simpa only [dist_eq_norm] using dist_triangle (x i) μ a
    _ ≤ 2 * radius ι B := by rw [norm_sub_rev μ a]; linarith

omit [Nonempty ι] in
theorem restore_error (a u μ : V ι) (hB : 0 < B) :
    ‖restore a B u - μ‖ = B * ‖u - standardize a B μ‖ := by
  have he : restore a B u - μ = B • (u - standardize a B μ) := by
    rw [restore, standardize, smul_sub, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hB]

theorem anchor_decode
    (hdec : ListGuarantee decode h K) (hK : 0 ≤ K)
    (hc : Certified x μ s B h) (hs : s.Nonempty) (hh : 0 < h) (hB : 0 < B)
    (ha : 0 < α) (ha' : α ≤ 1) (hl : Real.log (1/α) ≤ h)
    (hsize : 2 * α * Fintype.card U ≤ (s.card : ℝ))
    (a : V ι) (hanchor : ‖a - μ‖ ≤ radius ι B) :
    ∃ u ∈ decode (standardize a (2*B) ∘ x) (retained x a B) α (Real.sqrt (Fintype.card ι)),
      ‖restore a (2*B) u - μ‖ ≤ 2 * B * K * Real.exp 1 := by
  let t := near x μ s B
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hcount : 3*s.card ≤ 4*t.card := hc.anchor_count hh hB
  have hp : t.Nonempty := Finset.card_pos.mp (by have := hs.card_pos; omega)
  have hhalf : (s.card : ℝ) ≤ 2 * t.card := by exact_mod_cast (show s.card ≤ 2*t.card by omega)
  have htwo : (2:ℝ) ≤ 2^(2*h) :=
    le_self_pow₀ (by norm_num) (by omega)
  have he : (s.card : ℝ)*B^(2*h) ≤ t.card*(2*B)^(2*h) := by
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hhalf.trans (by rw [mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left htwo (by positivity))
  have htcert := (hc.restrict ht he).standard a (by positivity)
  have hsize' : α * ((retained x a B).card : ℝ) ≤ t.card := by
    have hx : ((retained x a B).card : ℝ) ≤ Fintype.card U := by
      exact_mod_cast Finset.card_le_univ _
    linarith [mul_le_mul_of_nonneg_left hx ha.le]
  have hr : ‖standardize a (2*B) μ‖ ≤ Real.sqrt (Fintype.card ι) := by
    rw [standardize, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity), norm_sub_rev]
    exact hanchor
  obtain ⟨u, hu, he'⟩ := (hdec (standardize a (2*B) ∘ x) (retained x a B) α (Real.sqrt (Fintype.card ι)) ha ha'
    (Real.sqrt_nonneg _)).2 _ t hp (near_retained hanchor) hsize' hr htcert
  refine ⟨u, hu, ?_⟩
  rw [restore_error a u μ (by positivity : 0 < 2*B), mul_assoc (2*B) K]
  exact mul_le_mul_of_nonneg_left (he'.trans
    (mul_le_mul_of_nonneg_left (scale_bound ha hh hl) hK)) (by positivity)

omit [Nonempty ι] in
/-- The covariance lift has a known radius. Consequently this invocation
does not need a second random anchor search. -/
theorem bounded_decode
    (hdec : ListGuarantee decode h K) (hK : 0 ≤ K)
    (hc : Certified x μ s B h) (hs : s.Nonempty) (hh : 0 < h) (hB : 0 < B)
    (ha : 0 < α) (ha' : α ≤ 1) (hl : Real.log (1/α) ≤ h)
    (hsize : α * Fintype.card U ≤ (s.card : ℝ))
    (R : ℝ) (hR : 0 ≤ R) (hμ : ‖μ‖ ≤ B * R) :
    ∃ u ∈ decode (standardize 0 B ∘ x) Finset.univ α R,
      ‖restore 0 B u - μ‖ ≤ B * K * Real.exp 1 := by
  have hr : ‖standardize 0 B μ‖ ≤ R := by
    rw [standardize, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_iff₀ hB]
    exact hμ
  obtain ⟨u, hu, he⟩ := (hdec (standardize 0 B ∘ x) Finset.univ α R ha ha' hR).2
    _ s hs (Finset.subset_univ _) (by simpa using hsize) hr (hc.standard 0 hB)
  refine ⟨u, hu, ?_⟩
  rw [restore_error 0 u μ hB, mul_assoc B K]
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left (scale_bound ha hh hl) hK)) hB.le

/-- The actual union of the lists returned for the sampled anchors. -/
def proposals (decode : (U → V ι) → Finset U → ℝ → ℝ → Finset (V ι))
    (x : U → V ι) (B α : ℝ) {m : ℕ} (b : Fin m → U) : Finset (V ι) := by
  classical
  exact Finset.univ.biUnion fun j =>
    (decode (standardize (x (b j)) (2*B) ∘ x) (retained x (x (b j)) B) α
      (Real.sqrt (Fintype.card ι))).image (restore (x (b j)) (2*B))

omit [Nonempty ι] in
theorem proposals_size
    (hdec : ListGuarantee decode h K) (ha : 0 < α) (ha' : α ≤ 1)
    (x : U → V ι) (B : ℝ) {m : ℕ} (b : Fin m → U) :
    ((proposals decode x B α b).card : ℝ) ≤ m * (4/α) := by
  classical
  let L := fun j => decode (standardize (x (b j)) (2*B) ∘ x)
    (retained x (x (b j)) B) α (Real.sqrt (Fintype.card ι))
  let F := fun j => (L j).image (restore (x (b j)) (2*B))
  have hs : ((proposals decode x B α b).card : ℝ) ≤ ∑ j, ((F j).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (Finset.univ.biUnion F).card ≤ ∑ j, (F j).card)
  refine hs.trans ?_
  calc
    _ ≤ ∑ _j : Fin m, (4/α) := by
      apply Finset.sum_le_sum
      intro j _
      have hi : (F j).card ≤ (L j).card := Finset.card_image_le
      exact (Nat.cast_le.mpr hi).trans
        (hdec (standardize (x (b j)) (2*B) ∘ x) (retained x (x (b j)) B) α
          (Real.sqrt (Fintype.card ι)) ha ha' (Real.sqrt_nonneg _)).1
    _ = _ := by simp

theorem proposals_hit
    (hdec : ListGuarantee decode h K) (hK : 0 ≤ K)
    (hc : Certified x μ s B h) (hs : s.Nonempty) (hh : 0 < h) (hB : 0 < B)
    (ha : 0 < α) (ha' : α ≤ 1) (hl : Real.log (1/α) ≤ h)
    (hsize : 2 * α * Fintype.card U ≤ (s.card : ℝ))
    {m : ℕ} (b : Fin m → U) (hb : ∃ j, b j ∈ near x μ s B) :
    ∃ y ∈ proposals decode x B α b, ‖y - μ‖ ≤ 2 * B * K * Real.exp 1 := by
  classical
  obtain ⟨j,hj⟩ := hb
  obtain ⟨u,hu,he⟩ := anchor_decode hdec hK hc hs hh hB ha ha' hl hsize
    (x (b j)) (Finset.mem_filter.mp hj).2
  refine ⟨restore (x (b j)) (2*B) u, ?_, he⟩
  unfold proposals
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩

end Decode

/-- Exact number of possible ordered anchor draws that avoid every index in a
given good set. Draws are independent and with replacement. -/
theorem miss_count [Fintype U] [DecidableEq U] (g : Finset U) (m : ℕ) :
    Fintype.card {b : Fin m → U // ∀ t, b t ∉ g} =
      (Fintype.card U - g.card)^m := by
  classical
  let e : {b : Fin m → U // ∀ t, b t ∉ g} ≃ (Fin m → ↥(Finset.univ \ g)) :=
    { toFun := fun b t => ⟨b.1 t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, b.2 t⟩⟩
      invFun := fun b => ⟨fun t => (b t).1, fun t => (Finset.mem_sdiff.mp (b t).2).2⟩
      left_inv := by intro b; rfl
      right_inv := by intro b; rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-- Conditional miss probability for uniform independent anchors on a fixed batch. -/
theorem miss_bound [Fintype U] [Nonempty U] (g : Finset U) (m : ℕ)
    {p : ℝ} (hgood : p * Fintype.card U ≤ (g.card : ℝ)) :
    (((Fintype.card U - g.card : ℕ) : ℝ)^m / (Fintype.card U : ℝ)^m) ≤ Real.exp (m * (-p)) := by
  have hn : 0 < (Fintype.card U : ℝ) := by positivity
  rw [← div_pow, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_sub (Finset.card_le_univ _)]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [div_le_iff₀ hn]
  linarith

/-- Difference pairs remove a common translation exactly. -/
def pair (x y : V ι) := (Real.sqrt 2)⁻¹ • (x - y)

omit [Fintype ι] in
theorem pair_shift (x y μ : V ι) : pair (μ+x) (μ+y) = pair x y := by
  simp [pair]

/-- Row-major vectorization of the rank-one covariance sample avoids
choosing a convention for off-diagonal entries of symmetric matrices. -/
def liftCov (y : V ι) : V (ι × ι) := WithLp.toLp 2 (fun t => y t.1 * y t.2)

theorem liftCov_distance (y : V ι) (Q : ι → ι → ℝ) :
    ‖liftCov y - WithLp.toLp 2 (fun t : ι × ι => Q t.1 t.2)‖^2 =
    ∑ i, ∑ j, (y i * y j - Q i j)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, liftCov]

theorem liftCov_form (y : V ι) (Q H : ι → ι → ℝ) :
    (∑ i, ∑ j, H i j * (y i * y j - Q i j)) =
      (∑ i, ∑ j, y i * H i j * y j) - (∑ i, ∑ j, H i j * Q i j) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring


/-! ### Population-to-empirical SOS transfer by a tensor Gram matrix -/

section Gram
variable {A : Type*} [Fintype A]

omit [Fintype ι] in
theorem SOS.cancel_pos {c : ℝ} (hc : 0 < c) {p : MvPolynomial ι ℝ}
    (hp : SOS (C c * p)) : SOS p := by
  have aux := (SOS.const (inv_nonneg.mpr hc.le)).mul hp
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc.ne', map_one, one_mul] at aux

omit [Fintype ι] in
/-- Polynomial Lagrange identity. The identity here is in the polynomial ring,
so its use requires no passage from pointwise nonnegativity to SOS. -/
theorem cauchy_sos (u v : A → MvPolynomial ι ℝ) :
    SOS ((∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2) := by
  apply SOS.cancel_pos (c := 2) (by norm_num)
  have hh : SOS (∑ i, ∑ j, (u i * v j - v i * u j) ^ 2) := by
    apply SOS.sum
    intro i
    apply SOS.sum
    intro j
    exact SOS.sq _
  have he (i j : A) : (u i * v j - v i * u j) ^ 2 =
      u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2 - 2 * ((u i * v i) * (u j * v j)) := by ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hh
  rw [map_ofNat]
  convert hh using 1
  ring

def gramForm (u : A → MvPolynomial ι ℝ) (E : A → A → ℝ) : MvPolynomial ι ℝ :=
  ∑ i, u i * (∑ j, C (E i j) * u j)

def frobSq (E : A → A → ℝ) : ℝ := ∑ i, ∑ j, (E i j)^2

omit [Fintype ι] in
/-- A Frobenius bound controls the quadratic form in the SOS order.
No positivity or symmetry assumption on the perturbation is needed. -/
theorem gram_perturbation (u : A → MvPolynomial ι ℝ) (E : A → A → ℝ)
    {t : ℝ} (ht : 0 < t) (hE : frobSq E ≤ t ^ 2) :
    SOS (C t * (∑ i, u i ^ 2) - gramForm u E) := by
  apply SOS.cancel_pos (c := 2*t) (by positivity)
  have hr (i : A) : SOS
      (C (t^2) * (u i)^2 + C (∑ j, (E i j)^2) * (∑ j, (u j)^2) -
        C (2*t) * (u i * (∑ j, C (E i j) * u j))) := by
    have hcs := cauchy_sos (fun j => C (E i j)) u
    have hsq := SOS.sq (C t * u i - ∑ j, C (E i j) * u j)
    simp only [map_sum, map_pow, map_mul, map_ofNat]
    convert hsq.add hcs using 1
    ring
  have hnorm : SOS (∑ i, u i ^ 2) := SOS.sum _ (fun i => SOS.sq (u i))
  have hh := (SOS.sum Finset.univ hr).add
    ((SOS.const (sub_nonneg.mpr hE)).mul hnorm)
  unfold frobSq at hh
  unfold gramForm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, map_sub, map_mul, map_ofNat, map_pow, map_sum] at hh ⊢
  convert hh using 1
  ring

omit [Fintype ι] in
theorem gramForm_sum (u : A → MvPolynomial ι ℝ) (s : Finset U)
    (E : U → A → A → ℝ) :
    gramForm u (fun i j => ∑ a ∈ s, E a i j) = ∑ a ∈ s, gramForm u (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gramForm]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    simp [gramForm, map_add, add_mul, mul_add, Finset.sum_add_distrib]

omit [Fintype ι] in
theorem gramForm_sub (u : A → MvPolynomial ι ℝ) (E F : A → A → ℝ) :
    gramForm u (fun i j => E i j - F i j) = gramForm u E - gramForm u F := by
  simp [gramForm, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem gramForm_scale (u : A → MvPolynomial ι ℝ) (c : ℝ) (E : A → A → ℝ) :
    gramForm u (fun i j => c * E i j) = C c * gramForm u E := by
  unfold gramForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, mul_assoc, ← Finset.mul_sum]
  ring

omit [Fintype ι] in
theorem gramForm_outer (u : A → MvPolynomial ι ℝ) (z : A → ℝ) :
    gramForm u (fun i j => z i * z j) = (∑ i, C (z i) * u i)^2 := by
  unfold gramForm
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Ordered tensor powers. Repeated indices automatically supply the
multinomial multiplicities in the polynomial identity. -/
def tensorPoly (ι : Type*) (h : ℕ) (a : Fin h → ι) : MvPolynomial ι ℝ :=
  ∏ j, X (a j)

def tensorCoord (x : V ι) (h : ℕ) (a : Fin h → ι) : ℝ := ∏ j, x (a j)

theorem tensor_expansion (w : ι → MvPolynomial ι ℝ) (h : ℕ) :
    (∑ i, w i)^h = ∑ a : Fin h → ι, ∏ j, w (a j) := by
  calc
    _ = ∏ _ : Fin h, ∑ i, w i := by simp
    _ = _ := by rw [Fintype.prod_sum]

theorem tensor_radius (ι : Type*) [Fintype ι] (h : ℕ) :
    ∑ a, (tensorPoly ι h a)^2 = radiusPoly ι ^ h := by
  rw [radiusPoly, tensor_expansion]
  simp only [tensorPoly, Finset.prod_pow]

theorem tensor_direction (x : V ι) (h : ℕ) :
    direction x ^ h = ∑ a, C (tensorCoord x h a) * tensorPoly ι h a := by
  rw [direction, tensor_expansion]
  simp only [tensorCoord, tensorPoly, map_prod, Finset.prod_mul_distrib]

def outerTensor (x : V ι) (h : ℕ) (a b : Fin h → ι) : ℝ :=
  tensorCoord x h a * tensorCoord x h b

theorem tensor_moment (x : U → V ι) (μ : V ι) (s : Finset U) (h : ℕ) :
    gramForm (tensorPoly ι h) (fun i j => ∑ a ∈ s, outerTensor (x a - μ) h i j)
      = moment x μ s h := by
  rw [gramForm_sum (tensorPoly ι h) s (fun a => outerTensor (x a - μ) h)]
  unfold moment
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_comm 2 h, pow_mul, tensor_direction]
  exact gramForm_outer (tensorPoly ι h) (tensorCoord (x i - μ) h)

/-- Entrywise difference between the empirical and population moment tensors. -/
def gramError (x : U → V ι) (μ : V ι) (s : Finset U) (h : ℕ)
    (G : (Fin h → ι) → (Fin h → ι) → ℝ) (i j : Fin h → ι) : ℝ :=
  (s.card : ℝ)⁻¹ * (∑ a ∈ s, outerTensor (x a - μ) h i j) - G i j

theorem gramError_identity (x : U → V ι) (μ : V ι) (s : Finset U) (hs : s.Nonempty)
    (h : ℕ) (G : (Fin h → ι) → (Fin h → ι) → ℝ) :
    C (s.card : ℝ) * gramForm (tensorPoly ι h) (gramError x μ s h G) =
      moment x μ s h - C (s.card : ℝ) * gramForm (tensorPoly ι h) G := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  unfold gramError
  rw [gramForm_sub, gramForm_scale, tensor_moment, mul_sub, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]

/-- The deterministic empirical transfer in Appendix D. The population
directional moment is the polynomial represented by G. -/
theorem empirical_certificate {x : U → V ι} {μ : V ι} {s : Finset U}
    {h : ℕ} {G : (Fin h → ι) → (Fin h → ι) → ℝ} {b B t : ℝ}
    (hs : s.Nonempty) (ht : 0 < t)
    (hpop : SOS (C b * radiusPoly ι ^ h - gramForm (tensorPoly ι h) G))
    (hdev : frobSq (gramError x μ s h G) ≤ t^2)
    (hbudget : b + t ≤ B ^ (2*h)) :
    Certified x μ s B h := by
  have hpert := gram_perturbation (tensorPoly ι h) _ ht hdev
  rw [tensor_radius] at hpert
  have hr : SOS (radiusPoly ι ^ h) := by
    rw [← tensor_radius]
    exact SOS.sum _ (fun i => SOS.sq (tensorPoly ι h i))
  have hrem := (SOS.const (sub_nonneg.mpr hbudget)).mul hr
  have aux := (SOS.const (Nat.cast_nonneg (α := ℝ) s.card)).mul
    ((hpop.add hpert).add hrem)
  have he := gramError_identity x μ s hs h G
  unfold Certified
  rw [map_mul]
  simp only [map_add, map_sub] at aux
  convert aux using 1
  linear_combination he

end Gram

section LinearCertificate

omit [Fintype ι] in
/-- Positive integer powers preserve this SOS comparison on the SOS cone. -/
theorem SOS.pow_sub {p q : MvPolynomial ι ℝ} (hp : SOS p) (hq : SOS q)
    (hd : SOS (p-q)) (h : ℕ) : SOS (p^h-q^h) := by
  induction h with
  | zero => simpa using (SOS.const (ι := ι) (le_refl (0 : ℝ)))
  | succ h ih =>
    rw [pow_succ, pow_succ]
    convert (ih.mul hp).add ((hq.pow h).mul hd) using 1
    ring

def evenMoment : ℕ → ℝ
  | 0 => 1
  | h + 1 => (2 * (h : ℝ) + 1) * evenMoment h

theorem evenMoment_nonneg (h : ℕ) : 0 ≤ evenMoment h := by
  induction h with
  | zero => simp [evenMoment]
  | succ h ih => rw [evenMoment]; positivity

theorem evenMoment_bound (h : ℕ) : evenMoment h ≤ (2 * (h : ℝ)) ^ h := by
  induction h with
  | zero => simp [evenMoment]
  | succ h ih =>
    rw [evenMoment, Nat.cast_succ, pow_succ, mul_comm (2 * (h : ℝ) + 1)]
    exact mul_le_mul (ih.trans (pow_le_pow_left₀ (by positivity) (by linarith) _))
      (by linarith) (by positivity) (by positivity)

/-- The SOS step for linear Gaussian moments. Q is the covariance form and
the polynomial identity for the Gaussian even moment is the premise hm. -/
theorem linear_moment_certificate {β : ℝ} (hβ : 0 ≤ β)
    {Q M : MvPolynomial ι ℝ} (hQ : SOS Q)
    (hupper : SOS (C β * radiusPoly ι - Q)) (h : ℕ)
    (hm : M = C (evenMoment h) * Q ^ h) :
    SOS (C ((2 * h * β : ℝ)^h) * radiusPoly ι ^ h - M) := by
  have hr : SOS (radiusPoly ι) := SOS.sum _ (fun i => SOS.sq (X i))
  have hs := (SOS.const hβ).mul hr
  have h₁ := (SOS.const (evenMoment_nonneg h)).mul (hs.pow_sub hQ hupper h)
  have h₂ := (SOS.const (sub_nonneg.mpr (evenMoment_bound h))).mul (hs.pow h)
  rw [hm, mul_pow, map_mul, map_pow]
  rw [map_sub] at h₂
  convert h₁.add h₂ using 1
  simp only [map_pow, map_mul, mul_pow]
  ring

end LinearCertificate


/-! ### Mean square and probability of empirical failure -/

section GramStatistics
open MeasureTheory
variable {A Ω : Type*} [Fintype A] [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]

def gramDot (E F : A → A → ℝ) : ℝ := ∑ i, ∑ j, E i j * F i j

theorem gramDot_self (E : A → A → ℝ) : gramDot E E = frobSq E := by
  simp only [gramDot, frobSq, pow_two]

theorem outer_frobSq (x : V ι) (h : ℕ) :
    frobSq (outerTensor x h) = ‖x‖ ^ (4*h) := by
  have hs : (∑ a, tensorCoord x h a ^ 2) = (‖x‖ ^ 2)^h := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ a : Fin h → ι, ∏ j, (x (a j))^2 := by
          simp only [tensorCoord, Finset.prod_pow]
      _ = ∏ _ : Fin h, ∑ i, x i ^ 2 := by rw [Fintype.prod_sum]
      _ = _ := by simp
  calc
    _ = (∑ a, tensorCoord x h a ^ 2) ^ 2 := by
      unfold frobSq outerTensor
      rw [sq (∑ a, tensorCoord x h a ^ 2), Finset.sum_mul_sum]
      simp only [mul_pow]
    _ = _ := by rw [hs, ← pow_mul, ← pow_mul]; congr 1; omega

theorem centered_square (E G : A → A → ℝ) :
    frobSq (fun i j => E i j - G i j) =
      frobSq E - 2 * gramDot E G + frobSq G := by
  simp only [frobSq, gramDot, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Centering reduces the expected squared Gram norm. The centering
condition below tests the mean Gram matrix against the fixed matrix G. -/
theorem centered_outer_variance (z : Ω → V ι) (h : ℕ)
    (G : (Fin h → ι) → (Fin h → ι) → ℝ)
    (hraw : Integrable (fun ω => ‖z ω‖ ^ (4*h)) P)
    (hlin : Integrable (fun ω => gramDot (outerTensor (z ω) h) G) P)
    (hmean : (∫ ω, gramDot (outerTensor (z ω) h) G ∂P) = frobSq G) :
    (∫ ω, frobSq (fun i j => outerTensor (z ω) h i j - G i j) ∂P) ≤
      ∫ ω, ‖z ω‖ ^ (4*h) ∂P := by
  simp_rw [centered_square, outer_frobSq]
  have hlin' : Integrable (fun ω => 2 * gramDot (outerTensor (z ω) h) G) P :=
    hlin.const_mul 2
  have hsub : Integrable (fun ω => ‖z ω‖ ^ (4*h) - 2 * gramDot (outerTensor (z ω) h) G) P :=
    hraw.sub hlin'
  rw [integral_add hsub (integrable_const (frobSq G)),
    integral_sub hraw hlin', integral_const_mul, hmean, integral_const]
  have hn : 0 ≤ frobSq G :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [probReal_univ, one_smul]
  linarith

theorem sum_gram_identity (s : Finset U) (Z : U → A → A → ℝ) :
    frobSq (fun i j => ∑ a ∈ s, Z a i j) =
    ∑ a ∈ s, ∑ b ∈ s, gramDot (Z a) (Z b) := by
  unfold frobSq gramDot
  simp only [pow_two, Finset.sum_mul_sum]
  calc
    _ = ∑ i, ∑ a ∈ s, ∑ j, ∑ b ∈ s, Z a i j * Z b i j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ a ∈ s, ∑ i, ∑ b ∈ s, ∑ j, Z a i j * Z b i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]

omit [IsProbabilityMeasure P] in
/-- The only statistical requirements are second moments and orthogonality
of different centered sample matrices. -/
theorem mean_gram_variance (s : Finset U) (hs : s.Nonempty)
    (Z : U → Ω → A → A → ℝ) {M : ℝ}
    (hint : ∀ a b, Integrable (fun ω => gramDot (Z a ω) (Z b ω)) P)
    (hoff : ∀ a b, a ≠ b → (∫ ω, gramDot (Z a ω) (Z b ω) ∂P) = 0)
    (hdiag : ∀ a, (∫ ω, frobSq (Z a ω) ∂P) ≤ M) :
    Integrable (fun ω => frobSq (fun i j =>
      (s.card : ℝ)⁻¹ * ∑ a ∈ s, Z a ω i j)) P ∧
    (∫ ω, frobSq (fun i j => (s.card : ℝ)⁻¹ * ∑ a ∈ s, Z a ω i j) ∂P) ≤ M / s.card := by
  classical
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have he (ω : Ω) : frobSq (fun i j => (s.card : ℝ)⁻¹ * ∑ a ∈ s, Z a ω i j) =
      ((s.card : ℝ)⁻¹)^2 * ∑ a ∈ s, ∑ b ∈ s, gramDot (Z a ω) (Z b ω) := by
    rw [← sum_gram_identity s (fun a => Z a ω)]
    simp only [frobSq, mul_pow, ← Finset.mul_sum]
  have hi (a : U) : Integrable (fun ω => ∑ b ∈ s, gramDot (Z a ω) (Z b ω)) P :=
    integrable_finsetSum s fun b _ => hint a b
  have hii := integrable_finsetSum s fun a _ => hi a
  simp_rw [he]
  refine ⟨hii.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => hi a)]
  calc
    _ ≤ ((s.card : ℝ)⁻¹)^2 * ∑ _a ∈ s, M := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro a ha
      rw [integral_finsetSum _ (fun b _ => hint a b), Finset.sum_eq_single_of_mem a ha]
      · simp_rw [gramDot_self]
        exact hdiag a
      · intro b _ hba
        exact hoff a b (Ne.symm hba)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

def centeredGram (x : Ω → U → V ι) (μ : V ι) (h : ℕ)
    (G : (Fin h → ι) → (Fin h → ι) → ℝ)
    (a : U) (ω : Ω) (i j : Fin h → ι) : ℝ :=
  outerTensor (x ω a - μ) h i j - G i j

/-- Markov's inequality converts the variance calculation into an empirical
SOS certificate with failure at most M / (|s| t²). The outer measure of the
failure event is bounded without assuming measurability of SOS membership. -/
theorem empirical_certificate_failure (x : Ω → U → V ι) (μ : V ι) (s : Finset U)
    (hs : s.Nonempty) (h : ℕ) (G : (Fin h → ι) → (Fin h → ι) → ℝ)
    {b B M t : ℝ} (ht : 0 < t)
    (hpop : SOS (C b * radiusPoly ι ^ h - gramForm (tensorPoly ι h) G))
    (hbudget : b + t ≤ B ^ (2*h))
    (hmeas : Measurable (fun ω => frobSq (gramError (x ω) μ s h G)))
    (hint : ∀ a c, Integrable (fun ω => gramDot (centeredGram x μ h G a ω)
      (centeredGram x μ h G c ω)) P)
    (hoff : ∀ a c, a ≠ c → (∫ ω, gramDot (centeredGram x μ h G a ω)
      (centeredGram x μ h G c ω) ∂P) = 0)
    (hdiag : ∀ a, (∫ ω, frobSq (centeredGram x μ h G a ω) ∂P) ≤ M) :
    P.real {ω | ¬ Certified (x ω) μ s B h} ≤ M / s.card / t^2 := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have he (ω : Ω) : (fun i j => (s.card : ℝ)⁻¹ *
      ∑ a ∈ s, centeredGram x μ h G a ω i j) = gramError (x ω) μ s h G := by
    funext i j
    simp only [centeredGram, gramError, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hv := mean_gram_variance s hs (centeredGram x μ h G) hint hoff hdiag
  simp_rw [he] at hv
  let bad := {ω | t^2 < frobSq (gramError (x ω) μ s h G)}
  have hb : MeasurableSet bad := measurableSet_lt measurable_const hmeas
  have hsub : {ω | ¬ Certified (x ω) μ s B h} ⊆ bad := by
    intro ω hω
    exact lt_of_not_ge fun hge => hω (empirical_certificate hs ht hpop hge hbudget)
  apply (measureReal_mono hsub).trans
  rw [le_div_iff₀ (by positivity : 0 < t^2)]
  have hu : Integrable (bad.indicator (fun _ => (1:ℝ))) P :=
    (integrable_const _).indicator hb
  have hlo : (fun ω => bad.indicator (fun _ => (1:ℝ)) ω * t^2) ≤
      (fun ω => frobSq (gramError (x ω) μ s h G)) := by
    intro ω
    by_cases hω : ω ∈ bad
    · simp only [Set.indicator_of_mem hω, one_mul]
      exact le_of_lt hω
    · simp only [Set.indicator_of_notMem hω, zero_mul]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he' := (integral_mono (hu.mul_const _) hv.1 hlo).trans hv.2
  rw [integral_mul_const] at he'
  change (∫ ω, bad.indicator (1 : Ω → ℝ) ω ∂P) * t^2 ≤ M / s.card at he'
  rwa [integral_indicator_one hb] at he'

end GramStatistics

end GMM.Anchors

end

/-! ## WellConditioned -/
/-!
# Well-conditioned Gaussian reference lists

The spectral parameter κ and the scale H of the list-decoding error
enter separately. Only κ multiplies the log accuracy in the degree.
We use the actual PSD optimizer and finite-sample law from GaussianLearner.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GMM.WellConditioned

open GaussianLearner

variable {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
  [DecidableEq J] [DecidableEq ι] [Nonempty J]

/-- The relative bounds from (16), absorbing the absolute constants into H. -/
structure Coverage (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (κ H : ℝ) : Prop where
  lower : ∀ i, (RelativeBounds.eigenvalues A B i)⁻¹ ≤ κ
  upper : ∀ i, RelativeBounds.eigenvalues A B i ≤ κ
  covariance : RelativeBounds.covarianceErrorSq A B ≤ κ ^ 2 * H ^ 2
  displacement : RelativeBounds.displacementSq B m n ≤ κ * H

def momentScale (κ H : ℝ) : ℝ := 2 * (κ ^ 3 * H ^ 2)

theorem momentScale_ge_one {κ H : ℝ} (hκ : 1 ≤ κ) (hH : 1 ≤ H) :
    1 ≤ momentScale κ H := by
  unfold momentScale
  have hz : 1 ≤ κ ^ 3 * H ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) (one_le_pow₀ hH)
  linarith

private theorem scale_bounds {κ H : ℝ} (hκ : 1 ≤ κ) (hH : 1 ≤ H) :
    κ * H ≤ κ ^ 3 * H ^ 2 ∧ κ ^ 2 * H ≤ κ ^ 3 * H ^ 2 ∧
      κ ^ 2 * H ^ 2 ≤ κ ^ 3 * H ^ 2 := by
  have hk0 : 0 ≤ κ := by linarith
  have hh0 : 0 ≤ H := by linarith
  have hk : κ ≤ κ ^ 3 := by simpa using pow_le_pow_right₀ hκ (by decide : 1 ≤ 3)
  have hhk : H ≤ H ^ 2 := by simpa using pow_le_pow_right₀ hH (by decide : 1 ≤ 2)
  have hk2 : κ ^ 2 ≤ κ ^ 3 := pow_le_pow_right₀ hκ (by decide)
  exact ⟨mul_le_mul hk hhk hh0 (by positivity), mul_le_mul hk2 hhk hh0 (by positivity),
    mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)⟩

theorem scalar_moment_bound {κ H F2 U2 : ℝ} (hκ : 1 ≤ κ) (hH : 1 ≤ H)
    (hF0 : 0 ≤ F2) (hU0 : 0 ≤ U2)
    (hF : F2 ≤ κ ^ 2 * H ^ 2) (hU : U2 ≤ κ * H) :
    (κ * F2 + U2) ^ 2 / 4 + F2 / 2 + κ * U2 ≤ momentScale κ H ^ 2 := by
  have hk0 : 0 ≤ κ := by linarith
  have hz : 1 ≤ κ ^ 3 * H ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) (one_le_pow₀ hH)
  obtain ⟨h1, h2, h3⟩ := scale_bounds hκ hH
  have hkF : κ * F2 ≤ κ ^ 3 * H ^ 2 := by
    exact (mul_le_mul_of_nonneg_left hF hk0).trans_eq (by ring)
  have hkU : κ * U2 ≤ κ ^ 3 * H ^ 2 := by
    exact (mul_le_mul_of_nonneg_left hU hk0).trans (by nlinarith only [h2])
  have hsq := (sq_le_sq₀ (add_nonneg (mul_nonneg hk0 hF0) hU0)
    (by linarith : 0 ≤ 2 * (κ ^ 3 * H ^ 2))).mpr
      (show κ * F2 + U2 ≤ 2 * (κ ^ 3 * H ^ 2) by linarith)
  have hz2 := pow_le_pow_right₀ hz (by decide : 1 ≤ 2)
  unfold momentScale
  nlinarith only [hsq, hF, h3, hkU, hz2, hz]

theorem positiveLog_moment_le (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {κ H : ℝ} (hκ : 1 ≤ κ) (hH : 1 ≤ H) (hc : Coverage A B m n κ H) :
    (∫ x, AffineHermite.gaussianDensity A m x *
      LogMixture.positiveLog (AffineHermite.gaussianDensity A m x /
        AffineHermite.gaussianDensity B n x) ^ 2) ≤ momentScale κ H ^ 2 := by
  apply (integral_mono (GaussianCertificates.positiveLog_moment_integrable A B m n)
    (RelativeGaussian.affineLogRatio_sq_integrable A B m n) (fun x =>
      mul_le_mul_of_nonneg_left (GaussianCertificates.positiveLog_sq_le_log_sq _)
        ((AffineHermite.gaussianDensity A m).nonneg x))).trans
  exact (RelativeBounds.affineLogRatio_second_moment_le A B m n κ hc.lower hc.upper).trans
    (scalar_moment_bound hκ hH (RelativeBounds.covarianceErrorSq_nonneg A B)
      (RelativeBounds.displacementSq_nonneg B m n) hc.covariance hc.displacement)

def degreeRequirement (ε κ H : ℝ) : ℝ :=
  (15 / 16 : ℝ) * κ * (κ ^ 2 * H ^ 2) + κ * H / 2 +
    6 * κ * Real.log (1 / Budget.rootTolerance ε (momentScale κ H))

def degree (ε κ H : ℝ) : ℕ := Nat.ceil (degreeRequirement ε κ H)

theorem degree_sufficient (ε κ H : ℝ) :
    degreeRequirement ε κ H ≤ (degree ε κ H : ℝ) + 1 :=
  (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

theorem component_degree_threshold {ε κ H F2 U2 : ℝ} {D : ℕ} (hκ : 1 ≤ κ)
    (hF : F2 ≤ κ ^ 2 * H ^ 2) (hU : U2 ≤ κ * H)
    (hD : degreeRequirement ε κ H ≤ (D : ℝ) + 1) :
    (15 / 16 : ℝ) * κ * F2 + U2 / 2 +
      6 * κ * Real.log (1 / Budget.rootTolerance ε (momentScale κ H)) ≤ (D : ℝ) + 1 := by
  have hk0 : 0 ≤ κ := by linarith
  have hh := mul_le_mul_of_nonneg_left hF hk0
  unfold degreeRequirement at hD
  linarith only [hh, hU, hD]

/-- Explicit upper bound after rounding. -/
theorem degree_le {ε κ H : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 1 ≤ κ) (hH : 1 ≤ H) :
    (degree ε κ H : ℝ) ≤ 87 * (κ ^ 3 * H ^ 2) + 12 * κ * Real.log (1 / ε) := by
  have hk : 0 < κ := by linarith
  have hh : 0 < H := by linarith
  have hz : 1 ≤ κ ^ 3 * H ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) (one_le_pow₀ hH)
  obtain ⟨h1, h2, _⟩ := scale_bounds hκ hH
  have h3 : κ ≤ κ * H := le_mul_of_one_le_right hk.le hH
  have h4 : κ ^ 2 ≤ κ ^ 2 * H := le_mul_of_one_le_right (sq_nonneg _) hH
  have hratio : 1 / Budget.rootTolerance ε (momentScale κ H) =
      ((2 : ℝ)^9 * κ^3 * H^2) * (1 / ε)^2 := by
    unfold Budget.rootTolerance momentScale
    field_simp
    ring
  have hlog : Real.log (1 / Budget.rootTolerance ε (momentScale κ H)) ≤
      9 + 3 * κ + 2 * H + 2 * Real.log (1 / ε) := by
    rw [hratio, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos hk, Real.log_le_sub_one_of_pos hh,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl := mul_le_mul_of_nonneg_left hlog hk.le
  have hpos : 0 ≤ degreeRequirement ε κ H := by
    have hn : 0 ≤ Real.log (1 / Budget.rootTolerance ε (momentScale κ H)) := by
      apply Real.log_nonneg
      rw [hratio]
      have hε2 : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa using hε1)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hκ))
          (one_le_pow₀ hH)) (one_le_pow₀ hε2)
    unfold degreeRequirement
    positivity
  unfold degree
  apply (Nat.ceil_lt_add_one hpos).le.trans
  unfold degreeRequirement
  linarith only [hl, h1, h2, h3, h4, hz]

/-- The exact log-weight specialization of the degree bound. The factor
log(2/w) keeps the estimate uniform when the weight bound is near one. -/
theorem degree_le_weight {ε κ C w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : 1 ≤ κ) (hC : 1 ≤ C) (hw : 0 < w) (hw1 : w ≤ 1) :
    (degree ε κ (C * Real.log (4 / w ^ 2)) : ℝ) ≤
      348 * C ^ 2 * κ ^ 3 * Real.log (2 / w) ^ 2 + 12 * κ * Real.log (1 / ε) := by
  have hr : 2 ≤ 2 / w := (le_div_iff₀ hw).mpr (by linarith)
  have hl : (1 : ℝ) / 2 ≤ Real.log (2 / w) := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hr)
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h2
    linarith
  have he : Real.log (4 / w ^ 2) = 2 * Real.log (2 / w) := by
    rw [show (4 : ℝ) / w ^ 2 = (2 / w) ^ 2 by rw [div_pow]; norm_num, Real.log_pow]
    norm_num
  have hH : 1 ≤ C * Real.log (4 / w ^ 2) :=
    one_le_mul_of_one_le_of_one_le hC (by linarith)
  apply (degree_le hε hε1 hκ hH).trans_eq
  rw [he]
  ring

section Physical

/-- Matrix of the Gaussian whitening map and covariance of its inverse. -/
def whitening (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' B.toLinearMap

def covariance (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : Matrix ι ι ℝ :=
  RelativeGaussian.relativeCovariance (whitening A.symm)

def frobSq (Q : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, Q i j ^ 2

/-- The two Loewner inequalities, expressed in quadratic forms. -/
def InBand (Q : Matrix ι ι ℝ) (α β : ℝ) : Prop :=
  ∀ x : ι → ℝ, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q.mulVec x) ∧
    x ⬝ᵥ (Q.mulVec x) ≤ β * (x ⬝ᵥ x)

theorem eigen_bounds (R : Matrix ι ι ℝ) (hR : R.PosDef) (α β : ℝ) (hs : InBand R α β) :
    ∀ i, α ≤ hR.isHermitian.eigenvalues i ∧ hR.isHermitian.eigenvalues i ≤ β := by
  intro i
  let x : ι → ℝ := hR.isHermitian.eigenvectorBasis i
  have hx : x ⬝ᵥ x = 1 := by
    have hnorm := EuclideanSpace.inner_eq_star_dotProduct
      (hR.isHermitian.eigenvectorBasis i) (hR.isHermitian.eigenvectorBasis i)
    simpa [x, inner_self_eq_norm_sq_to_K, hR.isHermitian.eigenvectorBasis.orthonormal.1 i] using
      hnorm.symm
  have he : x ⬝ᵥ (R.mulVec x) = hR.isHermitian.eigenvalues i := by
    rw [hR.isHermitian.eigenvalues_eq]
    simp [x]
  have h := hs x
  rw [hx, he, mul_one, mul_one] at h
  exact h

theorem relativeCovariance_eq (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    RelativeGaussian.relativeCovariance (RelativeGaussian.relativeMatrix A B) =
      whitening B * covariance A * (whitening B).transpose := by
  unfold covariance whitening RelativeGaussian.relativeCovariance RelativeGaussian.relativeMatrix
  rw [LinearMap.toMatrix'_comp, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem whitening_covariance (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    whitening B * covariance B * (whitening B).transpose = 1 := by
  rw [← relativeCovariance_eq]
  have hid : B.toLinearMap.comp B.symm.toLinearMap = LinearMap.id := by
    ext x i
    simp
  unfold RelativeGaussian.relativeCovariance RelativeGaussian.relativeMatrix
  rw [hid, LinearMap.toMatrix'_id, Matrix.transpose_one, Matrix.one_mul]

omit [DecidableEq ι] in
private theorem sandwich_form (W Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((W * Q * W.transpose).mulVec x) =
      W.transpose.mulVec x ⬝ᵥ (Q.mulVec (W.transpose.mulVec x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

private theorem whitened_form (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (x : ι → ℝ) :
    (whitening B).transpose.mulVec x ⬝ᵥ
        ((covariance B).mulVec ((whitening B).transpose.mulVec x)) =
      x ⬝ᵥ x := by
  rw [← sandwich_form, whitening_covariance, Matrix.one_mulVec]

theorem relative_band (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    {α β : ℝ} (hα : 0 < α) (hβ : α ≤ β)
    (hA : InBand (covariance A) α β) (hB : InBand (covariance B) α β) :
    InBand (RelativeGaussian.relativeCovariance (RelativeGaussian.relativeMatrix A B))
      (α / β) (β / α) := by
  have hb : 0 < β := hα.trans_le hβ
  intro x
  rw [relativeCovariance_eq, sandwich_form]
  have hq := hA ((whitening B).transpose.mulVec x)
  have hs := hB ((whitening B).transpose.mulVec x)
  rw [whitened_form] at hs
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hs.2 hα.le,
      mul_le_mul_of_nonneg_left hq.1 hb.le]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith only [mul_le_mul_of_nonneg_left hs.1 hb.le,
      mul_le_mul_of_nonneg_left hq.2 hα.le]

/-- Upper bound on the squared Euclidean norm after applying the whitening
map. Expanding the nonnegative square ‖x - α Bᵀ B x‖² avoids a square root. -/
theorem whitening_norm_sq (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) {α β : ℝ} (hα : 0 < α)
    (hB : InBand (covariance B) α β) (x : ι → ℝ) :
    α * (∑ i, ((whitening B).mulVec x i) ^ 2) ≤ ∑ i, x i ^ 2 := by
  let u := (whitening B).mulVec x
  let v := (whitening B).transpose.mulVec u
  have hform : α * (v ⬝ᵥ v) ≤ u ⬝ᵥ u := by
    have h := (hB ((whitening B).transpose.mulVec u)).1
    rw [whitened_form] at h
    exact h
  have hdot : v ⬝ᵥ x = u ⬝ᵥ u := by
    change (whitening B).transpose.mulVec u ⬝ᵥ x = u ⬝ᵥ (whitening B).mulVec x
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hs : 0 ≤ (x ⬝ᵥ x) - 2 * α * (v ⬝ᵥ x) + α ^ 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    nlinarith only [sq_nonneg (x i - α * v i)]
  rw [hdot] at hs
  change α * (∑ i, u i ^ 2) ≤ ∑ i, x i ^ 2
  have hfinal : α * (u ⬝ᵥ u) ≤ x ⬝ᵥ x := by
    linarith only [hs, mul_le_mul_of_nonneg_left hform hα.le]
  simpa only [dotProduct, pow_two] using hfinal

omit [DecidableEq ι] in
theorem frobSq_transpose (Q : Matrix ι ι ℝ) : frobSq Q.transpose = frobSq Q := by
  simp only [frobSq, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem whitening_frob_left (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) {α β : ℝ} (hα : 0 < α)
    (hB : InBand (covariance B) α β) (Q : Matrix ι ι ℝ) :
    α * frobSq (whitening B * Q) ≤ frobSq Q := by
  unfold frobSq
  conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
    whitening_norm_sq B hα hB (fun k => Q k j)

theorem covariance_error_bound (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    {α β : ℝ} (hα : 0 < α) (hB : InBand (covariance B) α β) :
    α ^ 2 * RelativeBounds.covarianceErrorSq A B ≤ frobSq (covariance A - covariance B) := by
  let M := covariance A - covariance B
  have he : RelativeBounds.covarianceErrorSq A B =
      frobSq (whitening B * M * (whitening B).transpose) := by
    have hm : whitening B * M * (whitening B).transpose =
        RelativeGaussian.relativeCovariance (RelativeGaussian.relativeMatrix A B) - 1 := by
      dsimp only [M]
      rw [Matrix.mul_sub, Matrix.sub_mul, whitening_covariance, relativeCovariance_eq]
    rw [hm]
    simp only [frobSq, Matrix.sub_apply, Matrix.one_apply, RelativeBounds.covarianceErrorSq]
  rw [he, pow_two, mul_assoc]
  apply le_trans _ (whitening_frob_left B hα hB M)
  apply mul_le_mul_of_nonneg_left _ hα.le
  rw [← frobSq_transpose (whitening B * M * (whitening B).transpose),
    Matrix.transpose_mul, Matrix.transpose_transpose]
  exact (whitening_frob_left B hα hB (whitening B * M).transpose).trans_eq
    (frobSq_transpose _)

/-- Translate the two unwhitened guarantees (16) and both covariance
sandwiches to the analytic hypotheses, including the relative spectrum. -/
theorem coverage_of_physical (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {α β H : ℝ} (hα : 0 < α) (hβ : α ≤ β)
    (hA : InBand (covariance A) α β) (hB : InBand (covariance B) α β)
    (hF : frobSq (covariance A - covariance B) ≤ β ^ 2 * H ^ 2)
    (hU : (∑ i, (m i - n i) ^ 2) ≤ β * H) :
    Coverage A B m n (β / α) H := by
  have hb : 0 < β := hα.trans_le hβ
  have hs := eigen_bounds _ (RelativeBounds.relativeCovariance_posDef A B) _ _
    (relative_band A B hα hβ hA hB)
  refine ⟨?_, fun i => (hs i).2, ?_, ?_⟩
  · intro i
    have hi := one_div_le_one_div_of_le (show 0 < α / β by positivity) (hs i).1
    simpa only [one_div, inv_div, RelativeBounds.eigenvalues] using hi
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < α ^ 2), mul_comm]
    exact (covariance_error_bound A B hα hB).trans hF
  · rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]
    have hh := whitening_norm_sq B hα hB (m - n)
    simpa only [whitening, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, Pi.sub_apply,
      RelativeBounds.displacementSq, RelativeGaussian.relativeOffset] using
      (hh.trans hU)

end Physical

/-- A feasible PSD witness at the sharpened degree. -/
theorem exists_kl_witness
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (κ H : ℝ) (hκ : 1 ≤ κ) (hH : 1 ≤ H)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) κ H)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (D : ℕ)
    (hD : degreeRequirement ε κ H ≤ (D : ℝ) + 1) :
    ∃ C : Feasible J (TensorHermite.Index ι D),
      Integrable (fun x => targetDensity w hw hsum A m x * Real.log
        (targetDensity w hw hsum A m x /
          Assembly.paperModel (AffineHermite.references J D B n) ε hε hε1 C x)) ∧
      Distances.kl (targetDensity w hw hsum A m)
        (Assembly.paperModel (AffineHermite.references J D B n) ε hε hε1 C) ≤ ε ^ 2 / 8 := by
  let R := AffineHermite.references J D B n
  let g : I → Density (volume : Measure (ι → ℝ)) :=
    fun i => AffineHermite.gaussianDensity (A i) (m i)
  let L := momentScale κ H
  let η := Budget.rootTolerance ε L
  have hL : 1 ≤ L := momentScale_ge_one hκ hH
  have hη : 0 < η := by
    have hp : 0 < L := by linarith
    dsimp only [η, Budget.rootTolerance]
    positivity
  have hcoeff (i : I) : ∃ c : TensorHermite.Index ι D → ℝ,
      (∫ x, R.reference (matchRef i) x *
        (Witness.expansion c (R.feature (matchRef i) x) -
          Real.sqrt (g i x / R.reference (matchRef i) x)) ^ 2) ≤ η ^ 2 := by
    have hdegree : (15 / 16 : ℝ) * κ *
        RelativeBounds.covarianceErrorSq (A i) (B (matchRef i)) +
        RelativeBounds.displacementSq (B (matchRef i)) (m i) (n (matchRef i)) / 2 +
        6 * κ * Real.log (1 / η) ≤ (D : ℝ) + 1 :=
      component_degree_threshold hκ
        (hcover i).covariance (hcover i).displacement hD
    obtain ⟨c, hc⟩ := GaussianApproximation.exists_coefficients
      (A i) (B (matchRef i)) (m i) (n (matchRef i)) κ hκ
      (hcover i).lower (hcover i).upper η hη D hdegree
    exact ⟨c, hc⟩
  choose c hc using hcoeff
  have href (j : J) (x : ι → ℝ) : 0 < R.reference j x :=
    AffineHermite.gaussianDensity_pos (B j) (n j) x
  have hg (i : I) (x : ι → ℝ) : 0 < g i x :=
    AffineHermite.gaussianDensity_pos (A i) (m i) x
  have hlog (i : I) : Integrable (fun x => g i x *
      LogMixture.positiveLog (g i x / R.reference (matchRef i) x) ^ 2) :=
    GaussianCertificates.positiveLog_moment_integrable
      (A i) (B (matchRef i)) (m i) (n (matchRef i))
  have hmoment (i : I) : (∫ x, g i x *
      LogMixture.positiveLog (g i x / R.reference (matchRef i) x) ^ 2) ≤ L ^ 2 :=
    positiveLog_moment_le (A i) (B (matchRef i))
      (m i) (n (matchRef i)) hκ hH (hcover i)
  obtain ⟨C, _, hInt, hKL⟩ := Assembly.exists_psd_kl_witness R w hw hsum g hg
    matchRef c href hε hε1 hL hc hlog hmoment
  exact ⟨C, hInt, hKL⟩

/-- Finite projected-subgradient learning conditional on a fixed covering list. -/
theorem fit_kl_tv_failure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (κ H : ℝ) (hκ : 1 ≤ κ) (hH : 1 ≤ H)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) κ H)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (D : ℕ)
    (hD : degreeRequirement ε κ H ≤ (D : ℝ) + 1)
    {s : ℕ} (hs : 0 < s) (sample : Fin s → Ω → ι → ℝ)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) = (targetDensity w hw hsum A m).toMeasure)
    (δ : ℝ) (hδ : 0 < δ)
    (hsample : Learner.sampleRequirement (J := J) (N := TensorHermite.Index ι D) ε δ ≤ s)
    (T : ℕ) (hT : 0 < T)
    (hiterations : Learner.iterationRequirement (J := J) (N := TensorHermite.Index ι D) ε ≤ T) :
    P.real {ω |
      5 * ε ^ 2 / 16 < Distances.kl (targetDensity w hw hsum A m)
        (learnedDensity B n D ε hε hε1 (fun i => sample i ω) T) ∨
      ε < Distances.tv (targetDensity w hw hsum A m)
        (learnedDensity B n D ε hε hε1 (fun i => sample i ω) T)} ≤ δ := by
  obtain ⟨C, hInt, hKL⟩ := exists_kl_witness w hw hsum A m B n matchRef κ H hκ hH
    hcover ε hε hε1 D hD
  exact Learner.kl_tv_failure_le_of_witness (AffineHermite.references J D B n)
    (targetDensity w hw hsum A m) ε hε hε1
    (fun j x => AffineHermite.gaussianDensity_pos (B j) (n j) x)
    (targetDensity_pos w hw hsum A m) C hInt hKL hs sample hindep hmeas hlaw
    hδ hsample T hT hiterations

theorem fit_tv_failure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (κ H : ℝ) (hκ : 1 ≤ κ) (hH : 1 ≤ H)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) κ H)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (D : ℕ)
    (hD : degreeRequirement ε κ H ≤ (D : ℝ) + 1)
    {s : ℕ} (hs : 0 < s) (sample : Fin s → Ω → ι → ℝ)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) = (targetDensity w hw hsum A m).toMeasure)
    (δ : ℝ) (hδ : 0 < δ)
    (hsample : Learner.sampleRequirement (J := J) (N := TensorHermite.Index ι D) ε δ ≤ s)
    (T : ℕ) (hT : 0 < T)
    (hiterations : Learner.iterationRequirement (J := J) (N := TensorHermite.Index ι D) ε ≤ T) :
    P.real {ω | ε < Distances.tv (targetDensity w hw hsum A m)
      (learnedDensity B n D ε hε hε1 (fun i => sample i ω) T)} ≤ δ := by
  apply (measureReal_mono (show {ω | ε < Distances.tv (targetDensity w hw hsum A m)
      (learnedDensity B n D ε hε hε1 (fun i => sample i ω) T)} ⊆
      {ω | 5 * ε ^ 2 / 16 < Distances.kl (targetDensity w hw hsum A m)
        (learnedDensity B n D ε hε hε1 (fun i => sample i ω) T) ∨
      ε < Distances.tv (targetDensity w hw hsum A m)
        (learnedDensity B n D ε hε hε1 (fun i => sample i ω) T)}
      from fun _ h => Or.inr h)).trans
  exact fit_kl_tv_failure w hw hsum A m B n matchRef κ H hκ hH hcover ε hε hε1 D hD
    hs sample hindep hmeas hlaw δ hδ hsample T hT hiterations

/-- Rounded degree, sample count and iteration count. -/
theorem fit_tv_failure_default {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (κ H : ℝ) (hκ : 1 ≤ κ) (hH : 1 ≤ H)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) κ H)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (sample : Fin (sampleCount (J := J) (ι := ι) (degree ε κ H) ε δ) → Ω → ι → ℝ)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) = (targetDensity w hw hsum A m).toMeasure) :
    P.real {ω | ε < Distances.tv (targetDensity w hw hsum A m)
      (learnedDensity B n (degree ε κ H) ε hε hε1 (fun i => sample i ω)
        (iterationCount (J := J) (ι := ι) (degree ε κ H) ε))} ≤ δ := by
  exact fit_tv_failure w hw hsum A m B n matchRef κ H hκ hH hcover ε hε hε1 (degree ε κ H)
    (degree_sufficient ε κ H) (sampleCount_pos _ _ _) sample hindep hmeas hlaw δ hδ
    (sampleCount_sufficient _ _ _) (iterationCount (J := J) (ι := ι) (degree ε κ H) ε)
    (iterationCount_pos _ _) (iterationCount_sufficient _ _)

end GMM.WellConditioned

end

/-! ## Complexity -/
/-!
# Explicit resource bounds for the PSD fitting stage

The sample and iteration counts below are the actual natural numbers in
GaussianLearner. The operation bound concerns the work expression in
Remark 1.11, with a separate multiplier for projection. In particular,
it does not assign finite arithmetic cost to an abstract Hilbert projection.
-/

noncomputable section
namespace GMM.Complexity

theorem rounded_le {B x : ℝ} {r : ℕ} (hB : 64 ≤ B) (hx : x ≤ B ^ r) :
    ((max 1 (Nat.ceil x) : ℕ) : ℝ) ≤ B ^ (r+1) := by
  have hb : 1 ≤ B := by linarith
  have hp : 1 ≤ B^r := one_le_pow₀ hb
  have hc : (Nat.ceil x : ℝ) ≤ B ^ r + 1 := by
    rcases le_total x 0 with h | h
    · rw [Nat.ceil_eq_zero.mpr h, Nat.cast_zero]
      linarith
    · exact (Nat.ceil_lt_add_one h).le.trans (by linarith)
  rw [Nat.cast_max, Nat.cast_one, pow_succ]
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le hp hb
  · nlinarith [mul_nonneg (show 0 ≤ B ^ r by linarith) (show 0 ≤ B - 2 by linarith)]

theorem unitBound {B : ℝ} (hB : 64 ≤ B) (r s : ℕ) (h : r ≤ s) :
    B ^ r ≤ B ^ s :=
  pow_le_pow_right₀ (by linarith : 1 ≤ B) h

/-- Polynomial dependence on each input, including the *logarithm* of
the inverse confidence parameter. -/
theorem raw_bounds {B j m ε δ : ℝ} (hB : 64 ≤ B)
    (hj : 1 ≤ j) (hm : 1 ≤ m) (hjB : j ≤ B) (hmB : m ≤ B)
    (he : 0 < ε) (he1 : ε ≤ 1) (hei : ε⁻¹ ≤ B)
    (hd : Real.log (2/δ) ≤ B) :
    let G := (j * m) * Real.sqrt (j * m) / (ε ^ 2 / 64)
    let W := Real.log (j * m / (ε ^ 2 / 64))
    let t := ε ^ 2 / 16
    2 * W ^ 2 / t ^ 2 * (j * m ^ 2 * Real.log (1 + 8 * G / t) +
      Real.log (2/δ)) ≤ B ^ 31 ∧ 4 * G ^ 2 / t ^ 2 ≤ B ^ 19 := by
  intro G W t
  have hb0 : 0 < B := by linarith
  have hj0 : 0 < j := by linarith
  have hm0 : 0 < m := by linarith
  have hM : j*m ≤ B^2 := by rw [sq]; exact mul_le_mul hjB hmB hm0.le hb0.le
  have hγ : (ε ^ 2 / 64)⁻¹ ≤ B ^ 3 := by
    calc
      _ = 64 * ε⁻¹ ^ 2 := by rw [inv_div, div_eq_mul_inv, inv_pow]
      _ ≤ B * B ^ 2 := by gcongr
      _ = _ := by ring
  have ht : t⁻¹ ≤ B ^ 3 := by
    have ht' : t⁻¹ ≤ (ε ^ 2 / 64)⁻¹ := by
      unfold t
      rw [inv_le_inv₀ (by positivity : 0 < ε^2 / 16) (by positivity : 0 < ε^2 / 64)]
      nlinarith [sq_nonneg ε]
    exact ht'.trans hγ
  have hW0 : 0 ≤ W := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity : (0:ℝ) < ε ^ 2 / 64)]
    have hM1 := one_le_mul_of_one_le_of_one_le hj hm
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]
  have hW : W ≤ B ^ 5 := by
    refine le_trans (b := j*m/(ε^2/64)) ?_ ?_
    · unfold W
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (j*m)/(ε^2/64))]
    rw [div_eq_mul_inv]
    calc
      _ ≤ B ^ 2 * B ^ 3 := by gcongr
      _ = _ := by ring
  have hG0 : 0 < G := by unfold G; positivity
  have hG : G ≤ B ^ 6 := by
    have hs : Real.sqrt (j*m) ≤ B := (Real.sqrt_le_iff).2 ⟨hb0.le,hM⟩
    unfold G
    rw [div_eq_mul_inv]
    calc
      _ ≤ B ^ 2 * B * B ^ 3 := by gcongr
      _ = _ := by ring
  have ht0 : 0 < t := by unfold t; positivity
  have hlog : Real.log (1 + 8 * G / t) ≤ B ^ 10 := by
    calc
      _ ≤ 1 + 8 * G / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 8 * G * t⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ B * B ^ 6 * B ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have hbr : j * m ^ 2 * Real.log (1 + 8 * G / t) + Real.log (2/δ) ≤ B ^ 14 := by
    have hl : 0 ≤ Real.log (1 + 8 * G / t) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hd' : Real.log (2/δ) ≤ B^13 :=
      hd.trans (by simpa only [pow_one] using unitBound hB 1 13 (by decide))
    calc
      _ ≤ B * B ^ 2 * B ^ 10 + B ^ 13 := by gcongr
      _ = 2 * B ^ 13 := by ring
      _ ≤ B * B ^ 13 := by gcongr; linarith
      _ = _ := by ring
  constructor
  · rw [div_eq_mul_inv (2 * W ^ 2), ← inv_pow]
    calc
      _ ≤ 2 * W ^ 2 * (t⁻¹)^2 * B ^ 14 :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
      _ ≤ B * (B ^ 5) ^ 2 * (B ^ 3) ^ 2 * B ^ 14 := by gcongr; linarith
      _ = _ := by ring
  · rw [div_eq_mul_inv, ← inv_pow]
    calc
      _ ≤ B * (B ^ 6) ^ 2 * (B ^ 3) ^ 2 := by gcongr; linarith
      _ = _ := by ring

/-- Remark 1.11 with its implementation-dependent projection multiplier L. -/
def work (j d m n T L : ℝ) :=
  j*d^3 + n*j*(d^2 + d*m) + n*j + T*(n*j*m^2 + j*m^3*L)

theorem work_le {B j d m n T L warm : ℝ} (hB : 64 ≤ B)
    (hj0 : 0 ≤ j) (hd0 : 0 ≤ d) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (_hT0 : 0 ≤ T) (hL0 : 0 ≤ L)
    (hj : j ≤ B) (hd : d ≤ B) (hm : m ≤ B)
    (hn : n ≤ B^32) (hT : T ≤ B^20) (hL : L ≤ B) (hw : warm ≤ B) :
    warm + work j d m n T L ≤ B^57 := by
  have hb0 : 0 < B := by linarith
  unfold work
  calc
    _ ≤ B + (B*B^3 + B^32*B*(B^2+B*B) + B^32*B +
              B^20*(B^32*B*B^2 + B*B^3*B)) := by gcongr
    _ = B + B^4 + 2*B^35 + B^33 + B^55 + B^25 := by ring
    _ ≤ 7 * B^55 := by
      have h1 : B ≤ B^55 := by simpa using unitBound hB 1 55 (by decide)
      linarith [unitBound hB 4 55 (by decide), unitBound hB 35 55 (by decide),
        unitBound hB 33 55 (by decide), unitBound hB 25 55 (by decide)]
    _ ≤ B * B^55 := by gcongr; linarith
    _ = B^56 := by ring
    _ ≤ B^57 := unitBound hB 56 57 (by decide)

/-- A direct stars-and-bars bound without a residual power of the degree. -/
theorem choose_bound (d D : ℕ) : (d+D).choose D ≤ (d+1)^D := by
  induction d generalizing D with
  | zero => simp
  | succ d hd =>
    induction D with
    | zero => simp
    | succ D hD =>
      have h := hd (D+1)
      rw [show d + (D+1) = d.succ + D by omega] at h
      rw [show d.succ + D.succ = (d.succ + D).succ by omega, Nat.choose]
      calc
        _ ≤ (d.succ+1)^D + (d+1)^(D+1) := by
          simp only [Nat.succ_eq_add_one] at hD h ⊢
          omega
        _ ≤ (d.succ+1)^D + (d.succ+1)^D * (d+1) := by
          rw [pow_succ (d+1) D]
          gcongr; omega
        _ = _ := by simp only [Nat.succ_eq_add_one]; rw [pow_succ]; ring

variable {J ι : Type*} [Fintype J] [Nonempty J] [Fintype ι] [DecidableEq ι]

theorem feature_bound (D : ℕ) :
    (Fintype.card (TensorHermite.Index ι D) : ℝ) ≤ ((Fintype.card ι : ℝ)+1)^D := by
  rw [TensorHermite.card_index]
  exact_mod_cast choose_bound (Fintype.card ι) D

/-- Direct bounds on the natural numbers used by the learner. -/
theorem rounded_counts {B ε δ : ℝ} {D : ℕ} (hB : 64 ≤ B)
    (hj : (Fintype.card J : ℝ) ≤ B) (hm : ((Fintype.card ι : ℝ)+1)^D ≤ B)
    (he : 0 < ε) (he1 : ε ≤ 1) (hei : ε⁻¹ ≤ B)
    (hd : Real.log (2/δ) ≤ B) :
    (GaussianLearner.sampleCount (J := J) (ι := ι) D ε δ : ℝ) ≤ B^32 ∧
    (GaussianLearner.iterationCount (J := J) (ι := ι) D ε : ℝ) ≤ B^20 := by
  have hj1 : (1:ℝ) ≤ Fintype.card J := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := J)))
  have hm1 : (1:ℝ) ≤ Fintype.card (TensorHermite.Index ι D) := by
    exact_mod_cast (Nat.succ_le_of_lt
      (Fintype.card_pos (α := TensorHermite.Index ι D)))
  have hr := raw_bounds hB hj1 hm1 hj ((feature_bound (ι := ι) D).trans hm) he he1 hei hd
  exact ⟨rounded_le (r := 31) hB hr.1, rounded_le (r := 19) hB hr.2⟩

/-- Resource envelope with explicit dependence on the confidence parameter. -/
def cap (d : ℝ) (E : ℕ) (δ : ℝ) := (d+1)^E * (1 + Real.log (2/δ))

theorem cap_pow (d : ℝ) (E r : ℕ) (δ : ℝ) :
    cap d E δ ^ r = (d+1)^(E*r) * (1 + Real.log (2/δ))^r := by
  rw [cap, mul_pow, pow_mul]

theorem cap_bounds {d ε δ : ℝ} {D E : ℕ}
    (hd : 1 ≤ d) (hE : 6 ≤ E) (hD : D ≤ E) (he : 0 < ε)
    (heE : 2 * Real.log ε⁻¹ ≤ (E:ℝ)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    64 ≤ cap d E δ ∧ d ≤ cap d E δ ∧ (d+1)^D ≤ cap d E δ ∧
    ε⁻¹ ≤ cap d E δ ∧ Real.log (2/δ) ≤ cap d E δ := by
  have hd0 : 1 ≤ d+1 := by linarith
  have hl : 0 ≤ Real.log (2/δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    linarith
  have hP : 1 ≤ (d+1)^E := one_le_pow₀ hd0
  have hbig : (d+1)^E ≤ cap d E δ := by
    unfold cap
    nlinarith [mul_nonneg (show 0 ≤ (d+1)^E by linarith) hl]
  refine ⟨?_, ?_, (pow_le_pow_right₀ hd0 hD).trans hbig, ?_, ?_⟩
  · apply le_trans _ hbig
    calc
      (64:ℝ) = 2^6 := by norm_num
      _ ≤ (d+1)^6 := by gcongr; linarith
      _ ≤ (d+1)^E := pow_le_pow_right₀ hd0 hE
  · apply le_trans _ hbig
    calc
      d ≤ (d+1)^1 := by rw [pow_one]; linarith
      _ ≤ (d+1)^E := pow_le_pow_right₀ hd0 (by omega)
  · apply le_trans _ hbig
    apply (Real.log_le_log_iff (by positivity : 0 < ε⁻¹) (by positivity : 0 < (d+1)^E)).mp
    rw [Real.log_pow]
    have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hlog
    have h2 : (1:ℝ)/2 ≤ Real.log (d+1) := by
      apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
        (by linarith : 2 ≤ d+1))
      linarith
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) E)]
  · unfold cap
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) hl]

/-- General and well-conditioned instances use the same finite fitting stage.
Choose E at least the degree and the external warm-stage exponents, increasing
it if necessary to absorb the list size and projection multiplier.
Then the total sample bound is (d+1)^(33E) (1+log(2/δ))^33 and the work expression
is bounded by (d+1)^(57E) (1+log(2/δ))^57. -/
theorem total_resources {D E : ℕ} {ε δ L nw tw : ℝ}
    (hd : 1 ≤ (Fintype.card ι : ℝ)) (hE : 6 ≤ E) (hD : D ≤ E)
    (he : 0 < ε) (he1 : ε ≤ 1) (heE : 2 * Real.log ε⁻¹ ≤ (E:ℝ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hj : (Fintype.card J : ℝ) ≤ cap (Fintype.card ι) E δ)
    (hL0 : 0 ≤ L) (hL : L ≤ cap (Fintype.card ι) E δ)
    (hnw : nw ≤ cap (Fintype.card ι) E δ)
    (htw : tw ≤ cap (Fintype.card ι) E δ) :
    let n : ℝ := GaussianLearner.sampleCount (J := J) (ι := ι) D ε δ
    let T : ℝ := GaussianLearner.iterationCount (J := J) (ι := ι) D ε
    let d : ℝ := Fintype.card ι
    let m : ℝ := Fintype.card (TensorHermite.Index ι D)
    nw + n ≤ (d+1)^(E*33) * (1 + Real.log (2/δ))^33 ∧
    tw + work (Fintype.card J) d m n T L ≤
      (d+1)^(E*57) * (1 + Real.log (2/δ))^57 := by
  intro n T d m
  let B := cap d E δ
  obtain ⟨hb,hdB,hmB,hei,hl⟩ := cap_bounds hd hE hD he heE hδ hδ1
  obtain ⟨hn,hT⟩ := rounded_counts hb hj hmB he he1 hei hl
  rw [← cap_pow, ← cap_pow]
  constructor
  · have hB : 64 ≤ B := hb
    have h1 : B ≤ B^32 := by simpa using unitBound hB 1 32 (by decide)
    calc
      _ ≤ B^32 + B^32 := add_le_add (hnw.trans h1) hn
      _ = 2 * B^32 := by ring
      _ ≤ B * B^32 := by gcongr; linarith
      _ = B^33 := by ring
  · exact work_le (j := Fintype.card J) (d := d) (m := m) (n := n) (T := T)
      hb (by positivity) (by unfold d; positivity) (by unfold m; positivity)
      (by unfold n; positivity) (by unfold T; positivity) hL0 hj hdB
      ((feature_bound (ι := ι) D).trans hmB) hn hT hL htw

/-- A simple explicit general-mixture exponent, valid for all Δ ≥ 1.
The factor 5000 avoids any numerical approximation of logarithms. -/
theorem degree_bound {ε Δ : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hΔ : 1 ≤ Δ) :
    (GaussianLearner.degree ε Δ : ℝ) ≤ 5000 * Δ^3 + 12 * Δ * Real.log ε⁻¹ := by
  have hp : 0 < Δ := by linarith
  have hp3 : 1 ≤ Δ^3 := one_le_pow₀ hΔ
  have h13 : Δ ≤ Δ^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hΔ (by decide : 1 ≤ 3))
  have h23 : Δ^2 ≤ Δ^3 := pow_le_pow_right₀ hΔ (by decide)
  have hlog : 0 ≤ Real.log ε⁻¹ := by
    apply Real.log_nonneg
    rw [← one_div, le_div_iff₀ he, one_mul]
    exact he1
  unfold GaussianLearner.degree
  rcases le_total (GaussianCertificates.degreeRequirement ε Δ) 0 with h | h
  · rw [Nat.ceil_eq_zero.mpr h, Nat.cast_zero]
    positivity
  apply (Nat.ceil_lt_add_one h).le.trans
  unfold GaussianCertificates.degreeRequirement
  have hid : 1 / Budget.rootTolerance ε (GaussianCertificates.momentScale Δ) =
      768 * Δ^3 * (ε⁻¹)^2 := by
    unfold Budget.rootTolerance GaussianCertificates.momentScale
    field_simp
    ring
  rw [hid, Real.log_mul (by positivity : 768 * Δ^3 ≠ 0) (by positivity : (ε⁻¹)^2 ≠ 0),
      Real.log_mul (by norm_num : (768 : ℝ) ≠ 0) (by positivity : Δ^3 ≠ 0),
      Real.log_pow, Real.log_pow]
  push_cast
  have hc : Real.log 768 ≤ 768 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 768)]
  have hl : Real.log Δ ≤ Δ := by linarith [Real.log_le_sub_one_of_pos hp]
  nlinarith [mul_le_mul_of_nonneg_left hc hp.le, mul_le_mul_of_nonneg_left hl hp.le]

end GMM.Complexity

end

/-! ## Clipping -/
/-!
# Frobenius projection in Appendix D

The orthogonal diagonalization is supplied as the output of a symmetric
eigensolver. The proof allows repeated eigenvalues and indefinite inputs.
-/

noncomputable section
open Matrix
open scoped BigOperators
namespace GMM.Clipping
open WellConditioned

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def clip (a b t : ℝ) : ℝ := min b (max a t)

theorem clip_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    a ≤ clip a b t ∧ clip a b t ≤ b :=
  ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩

theorem scalar {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) (t : ℝ) :
    (t - clip a b t)^2 + (clip a b t - y)^2 ≤ (t-y)^2 := by
  have hab := le_trans ha hb
  rcases le_total t a with ht | ht
  · rw [clip, max_eq_left ht, min_eq_right hab]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha)]
  · rw [clip, max_eq_right ht]
    rcases le_total b t with hu | hu
    · rw [min_eq_left hu]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)]
    · rw [min_eq_right hu]
      simp

/-- In the eigenbasis the off-diagonal terms cancel exactly. -/
theorem diagonal_bound (a b : ℝ) (m : ι → ℝ) (Q : Matrix ι ι ℝ)
    (hQ : ∀ i, a ≤ Q i i ∧ Q i i ≤ b) :
    frobSq (diagonal m - diagonal (fun i => clip a b (m i))) +
    frobSq (diagonal (fun i => clip a b (m i)) - Q) ≤
    frobSq (diagonal m - Q) := by
  unfold frobSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq] using
      scalar (hQ i).1 (hQ i).2 (m i)
  · simp [hij]

omit [DecidableEq ι] in
theorem frob_trace (X : Matrix ι ι ℝ) :
    frobSq X = (X * X.transpose).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]

def rotate (U X : Matrix ι ι ℝ) := U.transpose * X * U

theorem rotate_isometry (U X : Matrix ι ι ℝ) (h : U * U.transpose = 1) :
    frobSq (rotate U X) = frobSq X := by
  rw [frob_trace, frob_trace, rotate, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have e :
      U.transpose * X * U * (U.transpose * (X.transpose * U)) =
      U.transpose * (X * X.transpose) * U := by
    calc
      _ = U.transpose * X * (U * U.transpose) * X.transpose * U := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_cycle, h, Matrix.one_mul]

omit [DecidableEq ι] in
theorem rotate_sub (U X Y : Matrix ι ι ℝ) :
    rotate U (X-Y) = rotate U X - rotate U Y := by
  simp only [rotate, Matrix.mul_sub, Matrix.sub_mul]

theorem rotate_back (U X : Matrix ι ι ℝ) (hu : U.transpose * U = 1) :
    rotate U (U * X * U.transpose) = X := by
  unfold rotate
  calc
    _ = (U.transpose * U) * X * (U.transpose * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, Matrix.one_mul, Matrix.mul_one]

theorem rotate_diag_mem (U Q : Matrix ι ι ℝ) (hu : U.transpose * U = 1)
    {a b : ℝ} (hQ : InBand Q a b) (i : ι) :
    a ≤ rotate U Q i i ∧ rotate U Q i i ≤ b := by
  let v : ι → ℝ := fun j => U j i
  have hv : v ⬝ᵥ v = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, v,
      dotProduct] using congrArg (fun Z : Matrix ι ι ℝ => Z i i) hu
  have he : rotate U Q i i = v ⬝ᵥ Q.mulVec v := by
    unfold rotate
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, v]
  simpa only [he, hv, mul_one] using hQ v

/-- The complete projection inequality for any orthogonal eigendecomposition. -/
theorem pythagoras (U M Q : Matrix ι ι ℝ) (m : ι → ℝ)
    (hu : U.transpose * U = 1) (hv : U * U.transpose = 1)
    (hM : M = U * diagonal m * U.transpose)
    {a b : ℝ} (hQ : InBand Q a b) :
    let S := U * diagonal (fun i => clip a b (m i)) * U.transpose
    frobSq (M-S) + frobSq (S-Q) ≤ frobSq (M-Q) := by
  dsimp only
  rw [← rotate_isometry U _ hv, ← rotate_isometry U (_ - Q) hv,
      ← rotate_isometry U (M-Q) hv, rotate_sub, rotate_sub, rotate_sub, hM,
      rotate_back U _ hu, rotate_back U _ hu]
  exact diagonal_bound a b m _ (rotate_diag_mem U Q hu hQ)

theorem band_of_clip (U : Matrix ι ι ℝ) (m : ι → ℝ)
    (hv : U * U.transpose = 1) {a b : ℝ} (hab : a ≤ b) :
    InBand (U * diagonal (fun i => clip a b (m i)) * U.transpose) a b := by
  intro x
  let v := U.transpose.mulVec x
  have hh (y : ι → ℝ) : x ⬝ᵥ U.mulVec y = v ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec]
    have h : x ᵥ* U = v := by
      ext i
      simp [v, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [h]
  have hnorm : x ⬝ᵥ x = v ⬝ᵥ v := by
    have hz : U.mulVec v = x := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hv, Matrix.one_mulVec]
    exact (congrArg (fun t => x ⬝ᵥ t) hz.symm).trans (hh v)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh, hnorm]
  change a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (diagonal (fun i => clip a b (m i))).mulVec v ∧
    v ⬝ᵥ (diagonal (fun i => clip a b (m i))).mulVec v ≤ b * (v ⬝ᵥ v)
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_le_mul_of_nonneg_right (clip_mem hab (m i)).1 (sq_nonneg (v i))]
  · refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_le_mul_of_nonneg_right (clip_mem hab (m i)).2 (sq_nonneg (v i))]

end GMM.Clipping

end

/-! ## SampleSplit -/
/-!
# Combining a random reference list with the independent PSD fit

Use the product law of the first-stage experiment and a fresh batch. The
coverage event itself need not be measurable. For the product-probability
statement we require measurability of the joint failure event. We also
give the section-by-section guarantee without that hypothesis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace GMM.SampleSplit

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- If failure outside a first-stage exceptional set has small probability
in every fresh-sample section, then the joint failure budget is additive. -/
theorem split_failure (bad : Set Ω) (E : Set (Ω × Ξ)) (hE : MeasurableSet E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbad : P.real bad ≤ a)
    (hsec : ∀ x, x ∉ bad → Q.real (Prod.mk x ⁻¹' E) ≤ b) :
    (P.prod Q).real E ≤ a + b := by
  let S := toMeasurable P bad
  have hS : MeasurableSet S := measurableSet_toMeasurable P bad
  have hs : P S = P bad := measure_toMeasurable bad
  have hi : bad ⊆ S := subset_toMeasurable P bad
  have hbnd : P bad ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P bad)]
    exact ENNReal.ofReal_le_ofReal hbad
  have hx (x : Ω) :
      Q (Prod.mk x ⁻¹' E) ≤ S.indicator (fun _ => (1 : ℝ≥0∞)) x + ENNReal.ofReal b := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    · rw [Set.indicator_of_notMem hx, zero_add]
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q (Prod.mk x ⁻¹' E))]
      exact ENNReal.ofReal_le_ofReal (hsec x (fun h => hx (hi h)))
  have hm : (P.prod Q) E ≤ ENNReal.ofReal (a+b) := by
    rw [Measure.prod_apply hE, ENNReal.ofReal_add ha hb]
    refine (lintegral_mono hx).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_indicator hS,
      setLIntegral_const, lintegral_const, measure_univ, mul_one, one_mul, hs]
    exact add_le_add hbnd le_rfl
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
    (le_of_eq (ENNReal.toReal_ofReal (add_nonneg ha hb)))

/-- An amplification theorem does not need to exhibit a measurable selector.
The index function chosen here is used only inside the proof. -/
theorem from_lists {I J X : Type*} (L : Ω → J → X) (good : I → X → Prop)
    (E : Set (Ω × Ξ)) (hE : MeasurableSet E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlists : P.real {ω | ¬ ∀ i, ∃ j, good i (L ω j)} ≤ a)
    (hfit : ∀ ω, ∀ f : I → J, (∀ i, good i (L ω (f i))) →
      Q.real {ξ | (ω, ξ) ∈ E} ≤ b) :
    (P.prod Q).real E ≤ a+b := by
  apply split_failure _ E hE ha hb hlists
  intro ω hω
  have cov : ∀ i, ∃ j, good i (L ω j) := not_not.mp hω
  choose f hf using cov
  exact hfit ω f hf

variable {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
  [DecidableEq J] [DecidableEq ι] [Nonempty J]

abbrev White (ι : Type*) := (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)
abbrev Reference (ι : Type*) := White ι × (ι → ℝ)

/-- A reference list, a degree and the accuracy determine the algorithm,
independently of the matching and the mixture parameters. -/
def run (L : Ω → J → Reference ι) (D : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ} (X : Fin s → Ξ → ι → ℝ)
    (z : Ω × Ξ) : Density (volume : Measure (ι → ℝ)) :=
  GaussianLearner.learnedDensity (fun j => (L z.1 j).1) (fun j => (L z.1 j).2)
    D ε hε hε1 (fun i => X i z.2)
    (GaussianLearner.iterationCount (J := J) (ι := ι) D ε)

def failureEvent (p : Density (volume : Measure (ι → ℝ))) (L : Ω → J → Reference ι)
    (D : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : ℕ} (X : Fin s → Ξ → ι → ℝ) : Set (Ω × Ξ) :=
  {z | ε < Distances.tv p (run L D ε hε hε1 X z)}

omit [MeasurableSpace Ω] in
/-- Fixed-reference conditional guarantee for a list selected on the
first block, with no requirement on joint measurability. -/
theorem section_bound
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (m : I → ι → ℝ) (L : Ω → J → Reference ι)
    (Δ : ℝ) (hΔ : 1 ≤ Δ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (X : Fin (GaussianLearner.sampleCount (J := J) (ι := ι)
      (GaussianLearner.degree ε Δ) ε δ) → Ξ → ι → ℝ)
    (hind : iIndepFun X Q) (hmeas : ∀ i, AEMeasurable (X i) Q)
    (hlaw : ∀ i, Q.map (X i) = (GaussianLearner.targetDensity w hw hsum A m).toMeasure)
    (ω : Ω) (f : I → J)
    (hc : ∀ i, GaussianLearner.Coverage (A i) (L ω (f i)).1 (m i) (L ω (f i)).2 Δ) :
    Q.real {ξ | (ω,ξ) ∈ failureEvent (GaussianLearner.targetDensity w hw hsum A m)
      L (GaussianLearner.degree ε Δ) ε hε hε1 X} ≤ δ :=
  GaussianLearner.fit_tv_failure_default w hw hsum A m (fun j => (L ω j).1)
    (fun j => (L ω j).2) f Δ hΔ hc ε hε hε1 δ hδ X hind hmeas hlaw

end GMM.SampleSplit

end

/-! ## MainResults -/
/-!
# Reductions from random lists to the actual PSD learner

'general' uses one IK success guarantee for each eligible component and
each block. 'well_conditioned' consumes two high-probability lists as in
(16). These are conditional results. In particular the latter is downstream
of the empirical-certificate and decoding steps, not a proof of their laws.
The two experiments live on a product space. Only the conclusions about
the joint probability use measurability of the final failure event.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
namespace GMM.MainResults

open SampleSplit WellConditioned

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The geometric conclusions of Proposition C.2, with physical covariance
matrices encoded by inverse whitening maps. This is a predicate on a
candidate, not a theorem asserting that a candidate exists. -/
structure IK (A : White ι) (μ : ι → ℝ) (Δ : ℝ) (c : Reference ι) : Prop where
  spectral : ∀ v : ι → ℝ,
    Δ⁻¹ * (v ⬝ᵥ (covariance c.1).mulVec v) ≤ v ⬝ᵥ (covariance A).mulVec v ∧
    v ⬝ᵥ (covariance A).mulVec v ≤ Δ * (v ⬝ᵥ (covariance c.1).mulVec v)
  frobenius : RelativeBounds.covarianceErrorSq A c.1 ≤ Δ ^ 2
  mean : ∀ v : ι → ℝ, (v ⬝ᵥ (μ - c.2)) ^ 2 ≤
    Δ * (v ⬝ᵥ (covariance A).mulVec v + v ⬝ᵥ (covariance c.1).mulVec v)

omit [DecidableEq ι] in
private theorem congruence (W Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    W.transpose.mulVec x ⬝ᵥ Q.mulVec (W.transpose.mulVec x) =
    x ⬝ᵥ (W * Q * W.transpose).mulVec x := by
  symm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

theorem IK.coverage {A : White ι} {μ : ι → ℝ} {Δ : ℝ} {c : Reference ι}
    (h : IK A μ Δ c) (hΔ : 1 ≤ Δ) :
    GaussianLearner.Coverage A c.1 μ c.2 Δ := by
  have hd : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  let W := whitening c.1
  let R := RelativeGaussian.relativeCovariance (RelativeGaussian.relativeMatrix A c.1)
  have hs : InBand R Δ⁻¹ Δ := by
    intro x
    have hv := h.spectral ((whitening c.1).transpose.mulVec x)
    rw [congruence, whitening_covariance, Matrix.one_mulVec, congruence,
      ← relativeCovariance_eq] at hv
    exact hv
  have he := eigen_bounds R (RelativeBounds.relativeCovariance_posDef A c.1) _ _ hs
  refine ⟨?_, fun i => (he i).2, h.frobenius, ?_⟩
  · intro i
    have hi := one_div_le_one_div_of_le (inv_pos.mpr hd) (he i).1
    simpa only [one_div, inv_inv, RelativeBounds.eigenvalues, R] using hi
  · let u := W.mulVec (μ - c.2)
    have hform := h.mean ((whitening c.1).transpose.mulVec u)
    rw [congruence, ← relativeCovariance_eq, congruence,
      whitening_covariance, Matrix.one_mulVec] at hform
    have hdot : (whitening c.1).transpose.mulVec u ⬝ᵥ (μ - c.2) = u ⬝ᵥ u := by
      exact (show _ = u ⬝ᵥ (whitening c.1).mulVec (μ - c.2) by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose])
    rw [hdot] at hform
    have hb : (u ⬝ᵥ u)^2 ≤ Δ * (1+Δ) * (u ⬝ᵥ u) := by
      refine hform.trans ?_
      have hu := mul_le_mul_of_nonneg_left (hs u).2 hd.le
      dsimp only [R] at hu
      linarith
    have hdsp : RelativeBounds.displacementSq c.1 μ c.2 = u ⬝ᵥ u := by
      simp only [u, W, whitening, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe,
        RelativeBounds.displacementSq, RelativeGaussian.relativeOffset, dotProduct, pow_two]
    rw [hdsp]
    by_contra! hgt
    have hu : 0 < u ⬝ᵥ u := lt_trans (by positivity : 0 < Δ * (1+Δ)) hgt
    nlinarith [mul_lt_mul_of_pos_right hgt hu]

variable {Ω Ξ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [DecidableEq J]

def concatenate {s : ℕ} (L : Fin s → Ω → J → Reference ι) :
    Ω → (Fin s × J) → Reference ι := fun ω j => L j.1 ω j.2

/-- Probability part of the general reduction. L consists of independent
single-block outputs, padded with valid Gaussian references if necessary.
The inlier events E are used in the proof only. The external oracle bound
is needed only on a single block with sufficiently many inliers. -/
theorem general {s m : ℕ} [NeZero s] (hm : 0 < m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (wmin Δ ε δ : ℝ) (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i)
    (hΔ : 1 ≤ Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (L : Fin s → Ω → J → Reference ι) (E : I → Fin s → Fin m → Set Ω)
    (he : ∀ i t j, MeasurableSet (E i t j))
    (hi : ∀ i t, iIndepFun (fun j => (E i t j).indicator (fun _ => (1:ℝ))) P)
    (hwgt : ∀ i t j, P.real (E i t j) = w i)
    (hmass : 2 * Real.log 200 / wmin^2 ≤ m)
    (horacle : ∀ i t, P.real ({ω | ¬∃ j, IK (A i) (μ i) Δ (L t ω j)} ∩
      {ω | wmin/2*m ≤ ListReduction.count (E i t) ω}) ≤ 1/100)
    (hindBlocks : ∀ i, iIndepSet
      (fun t => {ω | ¬∃ j, IK (A i) (μ i) Δ (L t ω j)}) P)
    (hs : Real.log (Fintype.card I / (δ/2)) / Real.log 50 ≤ s)
    (X : Fin (GaussianLearner.sampleCount (J := Fin s × J) (ι := ι)
      (GaussianLearner.degree ε Δ) ε (δ/2)) → Ξ → ι → ℝ)
    (hind : iIndepFun X Q) (hmeas : ∀ i, AEMeasurable (X i) Q)
    (hlaw : ∀ i, Q.map (X i) = (GaussianLearner.targetDensity w hw hsum A μ).toMeasure)
    (hjoint : MeasurableSet (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (concatenate L) (GaussianLearner.degree ε Δ) ε hε hε1 X)) :
    (P.prod Q).real (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (concatenate L) (GaussianLearner.degree ε Δ) ε hε hε1 X) ≤ δ := by
  have hp : 0 < δ/2 := by positivity
  have hall := ListReduction.from_single_calls hm L (fun i => IK (A i) (μ i) Δ)
    E he hi hmin (fun i t j => (hlower i).trans_eq (hwgt i t j).symm)
    hmass horacle hindBlocks hp hs
  refine le_trans (from_lists (P := P) (Q := Q) (concatenate L)
      (fun i => IK (A i) (μ i) Δ) _ hjoint hp.le hp.le hall ?_) (by linarith)
  intro ω f hf
  exact section_bound w hw hsum A μ (concatenate L) Δ hΔ ε hε hε1 (δ/2) hp X
    hind hmeas hlaw ω f (fun i => (hf i).coverage hΔ)

variable [Fintype K] [Nonempty K] [DecidableEq K]

/-- Mean candidates and clipped covariance candidates are combined without
revealing the true matching to the algorithm. -/
def pairs (U : Ω → J → ι → ℝ) (V : Ω → K → White ι) :
    Ω → (J × K) → Reference ι := fun ω z => (V ω z.2, U ω z.1)

def meanOK (μ : ι → ℝ) (β H : ℝ) (u : ι → ℝ) : Prop :=
  (∑ i, (μ i - u i)^2) ≤ β * H

def covOK (A : White ι) (α β H : ℝ) (B : White ι) : Prop :=
  InBand (covariance B) α β ∧ frobSq (covariance A - covariance B) ≤ β^2 * H^2

omit [Nonempty I] in
/-- Probability part of Theorem 1.5 conditional on the two lists from
Appendix D. The per-list failures can be correlated. Only the PSD sample
must be independent of the entire list-generating experiment. -/
theorem well_conditioned
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (α β H ε δ : ℝ) (hα : 0 < α) (hβ : α ≤ β) (hH : 1 ≤ H)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hA : ∀ i, InBand (covariance (A i)) α β)
    (U : Ω → J → ι → ℝ) (V : Ω → K → White ι)
    (hu : P.real {ω | ¬∀ i, ∃ j, meanOK (μ i) β H (U ω j)} ≤ δ/4)
    (hv : P.real {ω | ¬∀ i, ∃ j, covOK (A i) α β H (V ω j)} ≤ δ/4)
    (X : Fin (GaussianLearner.sampleCount (J := J × K) (ι := ι)
      (WellConditioned.degree ε (β/α) H) ε (δ/2)) → Ξ → ι → ℝ)
    (hind : iIndepFun X Q) (hmeas : ∀ i, AEMeasurable (X i) Q)
    (hlaw : ∀ i, Q.map (X i) = (GaussianLearner.targetDensity w hw hsum A μ).toMeasure)
    (hjoint : MeasurableSet (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (pairs U V) (WellConditioned.degree ε (β/α) H) ε hε hε1 X)) :
    (P.prod Q).real (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (pairs U V) (WellConditioned.degree ε (β/α) H) ε hε hε1 X) ≤ δ := by
  have hp : 0 < δ/2 := by positivity
  have hκ : 1 ≤ β/α := (le_div_iff₀ hα).mpr (by linarith)
  have hall := ListReduction.product_coverage U V
    (fun i => meanOK (μ i) β H) (fun i => covOK (A i) α β H) hu hv
  refine le_trans (from_lists (P := P) (Q := Q) (pairs U V)
    (fun i c => meanOK (μ i) β H c.2 ∧ covOK (A i) α β H c.1)
    _ hjoint (show 0 ≤ δ/4+δ/4 by positivity) hp.le hall ?_) (by linarith)
  intro ω f hf
  exact WellConditioned.fit_tv_failure_default w hw hsum A μ
    (fun j => (pairs U V ω j).1) (fun j => (pairs U V ω j).2) f
    (β/α) H hκ hH (fun i =>
      coverage_of_physical _ _ _ _ hα hβ (hA i) (hf i).2.1 (hf i).2.2 (hf i).1)
    ε hε hε1 (δ/2) hp X hind hmeas hlaw

end GMM.MainResults

end

