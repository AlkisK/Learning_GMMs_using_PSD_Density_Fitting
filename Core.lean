module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.Probability.Independence.Integration
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Fintype.Option
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-! ## Density -/
/-!
# Probability densities and the two smoothing terms

This file treats reference densities and PSD candidate densities abstractly.
Gaussian/Hermite hypotheses belong in the separate analytic instantiation.
All real integrals used as masses carry an explicit integrability proof.
-/

noncomputable section

open MeasureTheory

namespace GMM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A nonnegative, integrable, normalized real density with respect to `μ`. -/
structure Density (μ : Measure X) where
  toFun : X → ℝ
  nonneg : ∀ x, 0 ≤ toFun x
  integrable : Integrable toFun μ
  mass_one : (∫ x, toFun x ∂μ) = 1

instance : CoeFun (Density μ) (fun _ => X → ℝ) := ⟨Density.toFun⟩

/-- The model in the draft, including both reference and envelope floors. -/
def smooth (γ : ℝ) (r h b : X → ℝ) (x : X) : ℝ :=
  (1 - 2 * γ) * r x + γ * h x + γ * b x

omit [MeasurableSpace X] in
theorem smooth_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    {r h b : X → ℝ} (hr : ∀ x, 0 ≤ r x) (hh : ∀ x, 0 ≤ h x)
    (hb : ∀ x, 0 ≤ b x) (x : X) :
    0 ≤ smooth γ r h b x := by
  have hc : 0 ≤ 1 - 2 * γ := by linarith
  exact add_nonneg (add_nonneg (mul_nonneg hc (hr x))
    (mul_nonneg hγ (hh x))) (mul_nonneg hγ (hb x))

theorem smooth_integrable (γ : ℝ) (r h b : Density μ) :
    Integrable (smooth γ r h b) μ := by
  exact ((r.integrable.const_mul (1 - 2 * γ)).add
    (h.integrable.const_mul γ)).add (b.integrable.const_mul γ)

theorem smooth_mass_one (γ : ℝ) (r h b : Density μ) :
    (∫ x, smooth γ r h b x ∂μ) = 1 := by
  unfold smooth
  have hadd := integral_add ((r.integrable.const_mul (1 - 2 * γ)).add
      (h.integrable.const_mul γ)) (b.integrable.const_mul γ)
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add (r.integrable.const_mul (1 - 2 * γ))
      (h.integrable.const_mul γ)]
  simp only [integral_const_mul, r.mass_one, h.mass_one, b.mass_one]
  ring

/-- A certified density, provided the smoothing weights are nonnegative. -/
def smoothedDensity (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (r h b : Density μ) : Density μ where
  toFun := smooth γ r h b
  nonneg := smooth_nonneg hγ hγ' r.nonneg h.nonneg b.nonneg
  integrable := smooth_integrable γ r h b
  mass_one := smooth_mass_one γ r h b

omit [MeasurableSpace X] in
theorem smooth_ge_floor {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    {r h b : X → ℝ} (hr : ∀ x, 0 ≤ r x) (hh : ∀ x, 0 ≤ h x)
    (x : X) : γ * b x ≤ smooth γ r h b x := by
  have hc : 0 ≤ 1 - 2 * γ := by linarith
  have hr' := mul_nonneg hc (hr x)
  have hh' := mul_nonneg hγ (hh x)
  unfold smooth
  linarith

omit [MeasurableSpace X] in
theorem smooth_pos {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    {r h b : X → ℝ} (hr : ∀ x, 0 ≤ r x) (hh : ∀ x, 0 ≤ h x)
    (hb : ∀ x, 0 < b x) (x : X) : 0 < smooth γ r h b x := by
  exact lt_of_lt_of_le (mul_pos hγ (hb x))
    (smooth_ge_floor hγ.le hγ' hr hh x)

omit [MeasurableSpace X] in
theorem smooth_le_envelope {γ M : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (hM : 1 ≤ M) {r h b : X → ℝ} (hb : ∀ x, 0 ≤ b x)
    (hrM : ∀ x, r x ≤ M * b x) (hhM : ∀ x, h x ≤ M * b x)
    (x : X) : smooth γ r h b x ≤ M * b x := by
  have hc : 0 ≤ 1 - 2 * γ := by linarith
  have hr' := mul_le_mul_of_nonneg_left (hrM x) hc
  have hh' := mul_le_mul_of_nonneg_left (hhM x) hγ
  have hbM : b x ≤ M * b x := by nlinarith [hb x]
  have hb' := mul_le_mul_of_nonneg_left hbM hγ
  unfold smooth
  nlinarith

/-- Relative loss; the denominator is fixed throughout fitting. -/
def relativeLoss (q b : X → ℝ) (x : X) : ℝ :=
  -Real.log (q x / b x)

omit [MeasurableSpace X] in
/-- The common envelope and positive floor give the bounded loss interval. -/
theorem relativeLoss_bounds {γ M : ℝ} (hγ : 0 < γ)
    {q b : X → ℝ} (hb : ∀ x, 0 < b x)
    (hlower : ∀ x, γ * b x ≤ q x) (hupper : ∀ x, q x ≤ M * b x)
    (x : X) :
    -Real.log M ≤ relativeLoss q b x ∧
      relativeLoss q b x ≤ Real.log (1 / γ) := by
  have hl : γ ≤ q x / b x := (le_div_iff₀ (hb x)).2 (hlower x)
  have hu : q x / b x ≤ M := (div_le_iff₀ (hb x)).2 (hupper x)
  have hq : 0 < q x / b x := lt_of_lt_of_le hγ hl
  constructor
  · exact neg_le_neg (Real.log_le_log hq hu)
  · have hlog := neg_le_neg (Real.log_le_log hγ hl)
    simpa only [relativeLoss, one_div, Real.log_inv] using hlog

end GMM

end

/-! ## PSD -/
/-!
# The algebraic and measure-theoretic core of PSD density fitting

The reference functions and features are arbitrary. In the GMM application the
references are Gaussian densities and the features are normalized Hermite
polynomials. This file does not assume, or claim to prove, that specific Hermite
construction. Its integral theorems explicitly require the weighted second
moments and their integrability.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace GMM.PSD

variable {X J N : Type*} [Fintype J] [Fintype N]

/-- A real quadratic form, in matrix notation. -/
def quadratic (A : Matrix N N ℝ) (v : N → ℝ) : ℝ :=
  v ⬝ᵥ A.mulVec v

/-- One reference density multiplied by its PSD feature quadratic. -/
def component (h : X → ℝ) (v : X → N → ℝ)
    (A : Matrix N N ℝ) (x : X) : ℝ :=
  h x * quadratic A (v x)

/-- The density model `r_A = ∑ j, h_j v_jᵀ A_j v_j`. -/
def density (h : J → X → ℝ) (v : J → X → N → ℝ)
    (A : J → Matrix N N ℝ) (x : X) : ℝ :=
  ∑ j, component (h j) (v j) (A j) x

/-- The reference-mixture regularizer `h_A = ∑ j, tr(A_j) h_j`. -/
def referenceMixture (h : J → X → ℝ) (A : J → Matrix N N ℝ)
    (x : X) : ℝ :=
  ∑ j, (A j).trace * h j x

/-- The background `b = (J N)⁻¹ ∑ j, h_j ‖v_j‖₂²`, written using identity blocks. -/
def background [DecidableEq N] (h : J → X → ℝ) (v : J → X → N → ℝ)
    (x : X) : ℝ :=
  ((Fintype.card J : ℝ) * (Fintype.card N : ℝ))⁻¹ *
    density h v (fun _ => (1 : Matrix N N ℝ)) x

theorem quadratic_nonneg {A : Matrix N N ℝ} (hA : A.PosSemidef)
    (v : N → ℝ) : 0 ≤ quadratic A v := by
  simpa [quadratic] using hA.dotProduct_mulVec_nonneg v

open scoped MatrixOrder in
/-- A PSD quadratic is bounded by its trace times the squared Euclidean length.

The proof factors `A = Bᵀ B` and applies finite Cauchy--Schwarz to each row of `B`.
No condition-number or eigenvalue lower bound is needed. -/
theorem quadratic_le_trace_mul {A : Matrix N N ℝ} (hA : A.PosSemidef)
    (v : N → ℝ) : quadratic A v ≤ A.trace * ∑ a, (v a) ^ 2 := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hquad : quadratic (star B * B) v = ∑ a, (∑ b, B a b * v b) ^ 2 := by
    rw [quadratic, Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    simp [Matrix.vecMul_transpose, dotProduct, Matrix.mulVec, pow_two]
  have htrace : (star B * B).trace = ∑ a, ∑ b, (B a b) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial, ← pow_two]
    exact Finset.sum_comm
  rw [hquad, htrace]
  calc
    ∑ a, (∑ b, B a b * v b) ^ 2
        ≤ ∑ a, (∑ b, (B a b) ^ 2) * ∑ b, (v b) ^ 2 := by
      exact Finset.sum_le_sum fun a _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B a) v
    _ = (∑ a, ∑ b, (B a b) ^ 2) * ∑ b, (v b) ^ 2 := by
      exact (Finset.sum_mul Finset.univ (fun a => ∑ b, (B a b) ^ 2)
        (∑ b, (v b) ^ 2)).symm

theorem component_nonneg {h : X → ℝ} {v : X → N → ℝ}
    {A : Matrix N N ℝ} (hh : ∀ x, 0 ≤ h x) (hA : A.PosSemidef)
    (x : X) : 0 ≤ component h v A x :=
  mul_nonneg (hh x) (quadratic_nonneg hA (v x))

theorem density_nonneg {h : J → X → ℝ} {v : J → X → N → ℝ}
    {A : J → Matrix N N ℝ} (hh : ∀ j x, 0 ≤ h j x)
    (hA : ∀ j, (A j).PosSemidef) (x : X) :
    0 ≤ density h v A x := by
  exact Finset.sum_nonneg fun j _ => component_nonneg (hh j) (hA j) x

theorem referenceMixture_nonneg {h : J → X → ℝ} {A : J → Matrix N N ℝ}
    (hh : ∀ j x, 0 ≤ h j x) (hA : ∀ j, (A j).PosSemidef) (x : X) :
    0 ≤ referenceMixture h A x := by
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA j).trace_nonneg (hh j x)

theorem background_nonneg [DecidableEq N] {h : J → X → ℝ}
    {v : J → X → N → ℝ} (hh : ∀ j x, 0 ≤ h j x) (x : X) :
    0 ≤ background h v x := by
  apply mul_nonneg
  · exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact density_nonneg hh (fun _ => Matrix.PosSemidef.one) x

theorem quadratic_one [DecidableEq N] (v : N → ℝ) :
    quadratic (1 : Matrix N N ℝ) v = ∑ a, (v a) ^ 2 := by
  simp [quadratic, dotProduct, pow_two]

theorem background_eq [DecidableEq N] (h : J → X → ℝ)
    (v : J → X → N → ℝ) (x : X) :
    background h v x =
      ((Fintype.card J : ℝ) * (Fintype.card N : ℝ))⁻¹ *
        ∑ j, h j x * ∑ a, (v j x a) ^ 2 := by
  simp only [background, density, component, quadratic_one]

theorem quadratic_eq_sum (A : Matrix N N ℝ) (v : N → ℝ) :
    quadratic A v = ∑ a, ∑ b, A a b * (v a * v b) := by
  simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem component_eq_sum (h : X → ℝ) (v : X → N → ℝ)
    (A : Matrix N N ℝ) (x : X) :
    component h v A x =
      ∑ a, ∑ b, A a b * (h x * v x a * v x b) := by
  simp only [component, quadratic_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

section Integration

variable [MeasurableSpace X] (μ : Measure X)

/-- Integrability is proved from the pairwise weighted feature products. -/
theorem component_integrable (h : X → ℝ) (v : X → N → ℝ)
    (A : Matrix N N ℝ)
    (hprod : ∀ a b, Integrable (fun x => h x * v x a * v x b) μ) :
    Integrable (component h v A) μ := by
  change Integrable (fun x => component h v A x) μ
  simp_rw [component_eq_sum]
  exact integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => (hprod a b).const_mul (A a b)

/-- Orthonormal weighted feature moments turn the integral into a trace.

This identity is linear and does not require positive semidefiniteness. -/
theorem integral_component_eq_trace [DecidableEq N]
    (h : X → ℝ) (v : X → N → ℝ) (A : Matrix N N ℝ)
    (hprod : ∀ a b, Integrable (fun x => h x * v x a * v x b) μ)
    (horth : ∀ a b, (∫ x, h x * v x a * v x b ∂μ) =
      if a = b then 1 else 0) :
    (∫ x, component h v A x ∂μ) = A.trace := by
  simp_rw [component_eq_sum]
  rw [integral_finsetSum _ (fun a _ =>
    integrable_finsetSum _ (fun b _ => (hprod a b).const_mul (A a b)))]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => (hprod a b).const_mul (A a b))]
  simp_rw [integral_const_mul, horth]
  simp [mul_ite]

theorem density_integrable (h : J → X → ℝ) (v : J → X → N → ℝ)
    (A : J → Matrix N N ℝ)
    (hprod : ∀ j a b, Integrable (fun x => h j x * v j x a * v j x b) μ) :
    Integrable (density h v A) μ := by
  exact integrable_finsetSum _ fun j _ =>
    component_integrable μ (h j) (v j) (A j) (hprod j)

/-- The total mass is exactly the sum of the PSD block traces. -/
theorem integral_density_eq_sum_trace [DecidableEq N]
    (h : J → X → ℝ) (v : J → X → N → ℝ)
    (A : J → Matrix N N ℝ)
    (hprod : ∀ j a b, Integrable (fun x => h j x * v j x a * v j x b) μ)
    (horth : ∀ j a b, (∫ x, h j x * v j x a * v j x b ∂μ) =
      if a = b then 1 else 0) :
    (∫ x, density h v A x ∂μ) = ∑ j, (A j).trace := by
  unfold density
  rw [integral_finsetSum _ (fun j _ =>
    component_integrable μ (h j) (v j) (A j) (hprod j))]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_component_eq_trace μ (h j) (v j) (A j) (hprod j) (horth j)

/-- Unit total trace gives a normalized density. -/
theorem integral_density_eq_one [DecidableEq N]
    (h : J → X → ℝ) (v : J → X → N → ℝ)
    (A : J → Matrix N N ℝ)
    (hprod : ∀ j a b, Integrable (fun x => h j x * v j x a * v j x b) μ)
    (horth : ∀ j a b, (∫ x, h j x * v j x a * v j x b ∂μ) =
      if a = b then 1 else 0)
    (htrace : ∑ j, (A j).trace = 1) :
    (∫ x, density h v A x ∂μ) = 1 := by
  rw [integral_density_eq_sum_trace μ h v A hprod horth, htrace]

theorem referenceMixture_integrable (h : J → X → ℝ)
    (A : J → Matrix N N ℝ) (hh : ∀ j, Integrable (h j) μ) :
    Integrable (referenceMixture h A) μ := by
  exact integrable_finsetSum _ fun j _ => (hh j).const_mul (A j).trace

theorem integral_referenceMixture_eq_one (h : J → X → ℝ)
    (A : J → Matrix N N ℝ) (hh : ∀ j, Integrable (h j) μ)
    (hmass : ∀ j, (∫ x, h j x ∂μ) = 1)
    (htrace : ∑ j, (A j).trace = 1) :
    (∫ x, referenceMixture h A x ∂μ) = 1 := by
  unfold referenceMixture
  rw [integral_finsetSum _ (fun j _ => (hh j).const_mul (A j).trace)]
  simp_rw [integral_const_mul, hmass, mul_one]
  exact htrace

theorem background_integrable [DecidableEq N]
    (h : J → X → ℝ) (v : J → X → N → ℝ)
    (hprod : ∀ j a b, Integrable (fun x => h j x * v j x a * v j x b) μ) :
    Integrable (background h v) μ := by
  exact (density_integrable μ h v (fun _ => 1) hprod).const_mul _

/-- Nonempty reference and feature index sets are essential for this normalization. -/
theorem integral_background_eq_one [DecidableEq N] [Nonempty J] [Nonempty N]
    (h : J → X → ℝ) (v : J → X → N → ℝ)
    (hprod : ∀ j a b, Integrable (fun x => h j x * v j x a * v j x b) μ)
    (horth : ∀ j a b, (∫ x, h j x * v j x a * v j x b ∂μ) =
      if a = b then 1 else 0) :
    (∫ x, background h v x ∂μ) = 1 := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold background
  rw [integral_const_mul, integral_density_eq_sum_trace μ h v (fun _ => 1) hprod horth]
  simp only [Matrix.trace_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel₀ (mul_ne_zero hJ hN)

end Integration

/-- The outer-product coefficient matrix associated with one polynomial. -/
def rankOne (c : N → ℝ) : Matrix N N ℝ := fun a b => c a * c b

/-- A rank-one PSD block evaluates to the square of the feature expansion. -/
theorem quadratic_rankOne (c v : N → ℝ) :
    quadratic (rankOne c) v = (∑ a, c a * v a) ^ 2 := by
  rw [quadratic_eq_sum, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [rankOne]
  ring

theorem rankOne_posSemidef (c : N → ℝ) : (rankOne c).PosSemidef := by
  have hr : rankOne c = Matrix.vecMulVec c (star c) := by
    ext a b
    simp [rankOne, Matrix.vecMulVec_apply]
  rw [hr]
  exact Matrix.posSemidef_vecMulVec_self_star c

theorem trace_rankOne (c : N → ℝ) : (rankOne c).trace = ∑ a, (c a) ^ 2 := by
  simp [Matrix.trace, rankOne, pow_two]

end GMM.PSD

end

/-! ## SquareRoot -/
noncomputable section
/-!
# Normalizing square-root density approximants

The first lemmas concern ordinary vectors.  The final theorem instantiates
them for real square-integrable functions under an arbitrary reference
measure.  Gaussian density ratios and Hermite polynomials are not yet
identified with these functions here.

The final estimate uses the convention
`H²(p,q) = ∫ (sqrt p - sqrt q)²`, with no factor `1/2`.
-/

namespace GMM.SquareRoot

/-- Taking the absolute value of an approximant cannot increase its pointwise
squared error against a nonnegative square-root density. -/
theorem abs_sub_sq_le {p f : ℝ} (hf : 0 ≤ f) :
    (|p| - f) ^ 2 ≤ (p - f) ^ 2 := by
  have hm := mul_nonneg hf (sub_nonneg.mpr (le_abs_self p))
  nlinarith [sq_abs p]

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize a vector; nonzero hypotheses are supplied on the theorems. -/
noncomputable def normalize (p : E) : E := ‖p‖⁻¹ • p

omit [NormedSpace ℝ E] in
/-- A strict error below one cannot approximate a unit vector by zero. -/
theorem approximant_ne_zero {f p : E} {η : ℝ}
    (hf : ‖f‖ = 1) (herror : ‖p - f‖ ≤ η) (hη : η < 1) :
    p ≠ 0 := by
  intro hp
  subst p
  simp only [zero_sub, norm_neg, hf] at herror
  linarith

omit [NormedSpace ℝ E] in
/-- Reverse triangle inequality controls the normalization factor. -/
theorem norm_error_le {f p : E} {η : ℝ}
    (hf : ‖f‖ = 1) (herror : ‖p - f‖ ≤ η) :
    |‖p‖ - 1| ≤ η := by
  simpa only [hf] using (abs_norm_sub_norm_le p f).trans herror

theorem norm_normalize {p : E} (hp : p ≠ 0) :
    ‖normalize p‖ = 1 := by
  have ht : 0 < ‖p‖ := norm_pos_iff.mpr hp
  simp [normalize, norm_smul, ht.ne']

/-- Exact cost of rescaling a nonzero vector to norm one. -/
theorem normalize_sub_self_norm {p : E} (hp : p ≠ 0) :
    ‖normalize p - p‖ = |1 - ‖p‖| := by
  have ht : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  calc
    ‖normalize p - p‖ = ‖(‖p‖⁻¹ - 1) • p‖ := by
      rw [normalize, sub_smul, one_smul]
    _ = |‖p‖⁻¹ - 1| * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = |(‖p‖⁻¹ - 1) * ‖p‖| := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg p)]
    _ = |1 - ‖p‖| := by rw [sub_mul, inv_mul_cancel₀ ht, one_mul]

/-- The generic normed-space normalization bound. -/
theorem normalized_error_le {f p : E} {η : ℝ}
    (hf : ‖f‖ = 1) (herror : ‖p - f‖ ≤ η) (hη : η < 1) :
    ‖normalize p - f‖ ≤ 2 * η := by
  have hp := approximant_ne_zero hf herror hη
  calc
    ‖normalize p - f‖ ≤ ‖normalize p - p‖ + ‖p - f‖ := by
      simpa only [dist_eq_norm] using dist_triangle (normalize p) p f
    _ = |‖p‖ - 1| + ‖p - f‖ := by
      rw [normalize_sub_self_norm hp, abs_sub_comm 1 ‖p‖]
    _ ≤ η + η := add_le_add (norm_error_le hf herror) herror
    _ = 2 * η := by ring

end Normed

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner-product space, normalization costs at most a factor two
in squared error when the original error is strictly below one.

No orthogonal-projection hypothesis is needed. -/
theorem normalized_sq_error_le_two {f p : E}
    (hf : ‖f‖ = 1) (herror : ‖p - f‖ < 1) :
    ‖normalize p - f‖ ^ 2 ≤ 2 * ‖p - f‖ ^ 2 := by
  have hp := approximant_ne_zero hf (le_refl ‖p - f‖) herror
  have ht : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hu : ‖normalize p‖ = 1 := norm_normalize hp
  have hscale : ‖p‖ • normalize p = p := by
    rw [normalize, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hinner : inner ℝ p f = ‖p‖ * inner ℝ (normalize p) f := by
    calc
      inner ℝ p f = inner ℝ (‖p‖ • normalize p) f := by rw [hscale]
      _ = ‖p‖ * inner ℝ (normalize p) f := real_inner_smul_left _ _ _
  have heq : ‖p - f‖ ^ 2 = ‖p‖ ^ 2 - 2 * inner ℝ p f + 1 := by
    rw [norm_sub_sq_real, hf]
    norm_num
  have hsq : ‖p - f‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (p - f)]
  have hip : 0 < inner ℝ p f := by
    nlinarith [sq_nonneg ‖p‖]
  have hc0 : 0 ≤ inner ℝ (normalize p) f := by
    apply le_of_lt
    apply (mul_pos_iff_of_pos_left ht).mp
    rw [← hinner]
    exact hip
  have hc1 : inner ℝ (normalize p) f ≤ 1 := by
    simpa only [hu, hf, mul_one] using real_inner_le_norm (normalize p) f
  have hueq : ‖normalize p - f‖ ^ 2 = 2 - 2 * inner ℝ (normalize p) f := by
    rw [norm_sub_sq_real, hu, hf]
    ring
  rw [hinner] at heq
  nlinarith [sq_nonneg (‖p‖ - inner ℝ (normalize p) f),
    mul_nonneg hc0 (sub_nonneg.mpr hc1)]

/-- The sharp squared-error form used for normalized squared polynomials. -/
theorem normalized_sq_error_le {f p : E} {η : ℝ}
    (hf : ‖f‖ = 1) (herror : ‖p - f‖ ≤ η) (hη : η < 1) :
    ‖normalize p - f‖ ^ 2 ≤ 2 * η ^ 2 := by
  have hnorm := normalized_sq_error_le_two hf (lt_of_le_of_lt herror hη)
  have hη0 : 0 ≤ η := (norm_nonneg (p - f)).trans herror
  nlinarith [norm_nonneg (p - f)]

end Hilbert

section Functions

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Identify the real `L²` norm with the integral used in the paper. -/
theorem norm_toLp_sq_eq_integral {p : α → ℝ} (hp : MemLp p 2 μ) :
    ‖hp.toLp p‖ ^ 2 = ∫ x, p x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x hx
  simp [hx]

theorem integral_sub_sq_eq_norm {p f : α → ℝ}
    (hp : MemLp p 2 μ) (hf : MemLp f 2 μ) :
    (∫ x, (p x - f x) ^ 2 ∂μ) = ‖hp.toLp p - hf.toLp f‖ ^ 2 := by
  rw [← MemLp.toLp_sub hp hf]
  exact (norm_toLp_sq_eq_integral (hp.sub hf)).symm

/-- The normalizing mass is strictly positive under error below one. -/
theorem integral_sq_pos_of_approximation {p f : α → ℝ}
    (hp : MemLp p 2 μ) (hf : MemLp f 2 μ)
    (hfunit : (∫ x, f x ^ 2 ∂μ) = 1)
    (herror : (∫ x, (p x - f x) ^ 2 ∂μ) < 1) :
    0 < ∫ x, p x ^ 2 ∂μ := by
  have hfnorm : ‖hf.toLp f‖ = 1 := by
    have hs := norm_toLp_sq_eq_integral hf
    rw [hfunit] at hs
    nlinarith [norm_nonneg (hf.toLp f)]
  rw [integral_sub_sq_eq_norm hp hf] at herror
  have herrnorm : ‖hp.toLp p - hf.toLp f‖ < 1 := by
    nlinarith [norm_nonneg (hp.toLp p - hf.toLp f)]
  have hpne := approximant_ne_zero hfnorm (le_refl _) herrnorm
  rw [← norm_toLp_sq_eq_integral hp]
  exact sq_pos_of_pos (norm_pos_iff.mpr hpne)

/-- Squaring and dividing by the nonzero mass produces a normalized density
relative to the reference measure. -/
theorem normalized_square_integral_one {p : α → ℝ}
    (hpos : 0 < ∫ x, p x ^ 2 ∂μ) :
    (∫ x, p x ^ 2 / (∫ y, p y ^ 2 ∂μ) ∂μ) = 1 := by
  rw [integral_div, div_self (ne_of_gt hpos)]

/-- The pointwise absolute-value contraction also holds after integration. -/
theorem integral_abs_sub_sq_le {p f : α → ℝ}
    (hp : MemLp p 2 μ) (hf : MemLp f 2 μ)
    (hfpos : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (∫ x, (|p x| - f x) ^ 2 ∂μ) ≤ ∫ x, (p x - f x) ^ 2 ∂μ := by
  have hpabs : MemLp (fun x => |p x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using hp.norm
  apply integral_mono_ae (hpabs.sub hf).integrable_sq (hp.sub hf).integrable_sq
  filter_upwards [hfpos] with x hx
  exact abs_sub_sq_le hx

/-- Normalize a square-root approximant and take its absolute value.

With `μ` the reference Gaussian, `f = sqrt(q/h)` and `p = P`, the left side
is the square-root-density error of the normalized squared polynomial.
The hypotheses explicitly require membership in `L²`, normalization, and
nonnegativity of the target square root. -/
theorem normalized_abs_integral_sq_le {p f : α → ℝ} {η : ℝ}
    (hp : MemLp p 2 μ) (hf : MemLp f 2 μ)
    (hfpos : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfunit : (∫ x, f x ^ 2 ∂μ) = 1)
    (hη0 : 0 ≤ η) (hη : η < 1)
    (herror : (∫ x, (p x - f x) ^ 2 ∂μ) ≤ η ^ 2) :
    (∫ x, (|p x| / Real.sqrt (∫ y, p y ^ 2 ∂μ) - f x) ^ 2 ∂μ)
      ≤ 2 * η ^ 2 := by
  have hfnorm : ‖hf.toLp f‖ = 1 := by
    have hs := norm_toLp_sq_eq_integral hf
    rw [hfunit] at hs
    nlinarith [norm_nonneg (hf.toLp f)]
  have herrnorm : ‖hp.toLp p - hf.toLp f‖ ≤ η := by
    rw [integral_sub_sq_eq_norm hp hf] at herror
    nlinarith [norm_nonneg (hp.toLp p - hf.toLp f)]
  have hnorm : Real.sqrt (∫ y, p y ^ 2 ∂μ) = ‖hp.toLp p‖ := by
    rw [← norm_toLp_sq_eq_integral hp, Real.sqrt_sq (norm_nonneg _)]
  let c : ℝ := ‖hp.toLp p‖⁻¹
  have hs : MemLp (fun x => c * p x) 2 μ := hp.const_mul c
  have hslp : hs.toLp (fun x => c * p x) = normalize (hp.toLp p) := rfl
  have hbound : (∫ x, (|c * p x| - f x) ^ 2 ∂μ) ≤ 2 * η ^ 2 := by
    calc
      (∫ x, (|c * p x| - f x) ^ 2 ∂μ)
          ≤ ∫ x, (c * p x - f x) ^ 2 ∂μ := integral_abs_sub_sq_le hs hf hfpos
      _ = ‖hs.toLp (fun x => c * p x) - hf.toLp f‖ ^ 2 :=
        integral_sub_sq_eq_norm hs hf
      _ = ‖normalize (hp.toLp p) - hf.toLp f‖ ^ 2 := by rw [hslp]
      _ ≤ 2 * η ^ 2 := normalized_sq_error_le hfnorm herrnorm hη
  rw [hnorm]
  convert hbound using 1
  congr 1
  funext x
  dsimp [c]
  rw [abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

/-- Complete deterministic certificate for the normalized square: nonnegative,
mass one, and squared square-root error at most `2 * η²`.

This is a density with respect to `μ`.  Applying it to a Gaussian reference
measure still requires constructing the `MemLp` hypotheses and establishing
the polynomial approximation bound. -/
theorem normalized_square_density_certificate {p f : α → ℝ} {η : ℝ}
    (hp : MemLp p 2 μ) (hf : MemLp f 2 μ)
    (hfpos : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfunit : (∫ x, f x ^ 2 ∂μ) = 1)
    (hη0 : 0 ≤ η) (hη : η < 1)
    (herror : (∫ x, (p x - f x) ^ 2 ∂μ) ≤ η ^ 2) :
    (∀ x, 0 ≤ p x ^ 2 / (∫ y, p y ^ 2 ∂μ)) ∧
      (∫ x, p x ^ 2 / (∫ y, p y ^ 2 ∂μ) ∂μ) = 1 ∧
      (∫ x, (Real.sqrt (p x ^ 2 / (∫ y, p y ^ 2 ∂μ)) - f x) ^ 2 ∂μ)
        ≤ 2 * η ^ 2 := by
  have hηsq : η ^ 2 < 1 := by nlinarith
  have hmass := integral_sq_pos_of_approximation hp hf hfunit
    (lt_of_le_of_lt herror hηsq)
  refine ⟨fun x => div_nonneg (sq_nonneg _) hmass.le,
    normalized_square_integral_one hmass, ?_⟩
  have hbound := normalized_abs_integral_sq_le hp hf hfpos hfunit hη0 hη herror
  simpa only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs] using hbound

end Functions

end GMM.SquareRoot

end

/-! ## Learning -/
/-!
# The deterministic statistical-learning reduction

These theorems prove the implication on a uniform-convergence event.
They do not assert that this event has high probability, nor that an optimizer
achieves its input tolerance. Those are separate mathematical obligations.
-/

noncomputable section

open MeasureTheory

namespace GMM

variable {Θ : Type*}

/-- Approximate ERM costs two uniform deviations and one optimization error. -/
theorem population_oracle
    (L Lhat : Θ → ℝ) (S : Set Θ) (astar ahat : Θ)
    (ζ τ : ℝ)
    (hstar : astar ∈ S) (hhat : ahat ∈ S)
    (hdev : ∀ a ∈ S, |Lhat a - L a| ≤ ζ)
    (hopt : Lhat ahat ≤ Lhat astar + τ) :
    L ahat ≤ L astar + 2 * ζ + τ := by
  have hs := (abs_le.mp (hdev astar hstar)).2
  have hh := (abs_le.mp (hdev ahat hhat)).1
  linarith

/-- Adding an `a`-independent constant turns a loss oracle inequality into KL. -/
theorem kl_oracle
    (KL L Lhat : Θ → ℝ) (S : Set Θ) (astar ahat : Θ)
    (C κ ζ τ : ℝ)
    (hstar : astar ∈ S) (hhat : ahat ∈ S)
    (hshift : ∀ a ∈ S, KL a = L a + C)
    (hdev : ∀ a ∈ S, |Lhat a - L a| ≤ ζ)
    (hopt : Lhat ahat ≤ Lhat astar + τ)
    (hwitness : KL astar ≤ κ) :
    KL ahat ≤ κ + 2 * ζ + τ := by
  have horacle := population_oracle L Lhat S astar ahat ζ τ hstar hhat hdev hopt
  rw [hshift astar hstar] at hwitness
  rw [hshift ahat hhat]
  linarith

/-- The particular error budget used in the draft, conditional on its inputs. -/
theorem paper_kl_budget
    (KL L Lhat : Θ → ℝ) (S : Set Θ) (astar ahat : Θ)
    (C ε : ℝ)
    (hstar : astar ∈ S) (hhat : ahat ∈ S)
    (hshift : ∀ a ∈ S, KL a = L a + C)
    (hdev : ∀ a ∈ S, |Lhat a - L a| ≤ ε ^ 2 / 16)
    (hopt : Lhat ahat ≤ Lhat astar + ε ^ 2 / 16)
    (hwitness : KL astar ≤ ε ^ 2 / 8) :
    KL ahat ≤ 5 * ε ^ 2 / 16 := by
  have h := kl_oracle KL L Lhat S astar ahat C (ε ^ 2 / 8)
    (ε ^ 2 / 16) (ε ^ 2 / 16) hstar hhat hshift hdev hopt hwitness
  linarith

/-- Scalar last step if a Pinsker inequality with the paper's TV convention
has already been established. This theorem does not prove Pinsker. -/
theorem tv_of_pinsker_and_kl {tv kl ε : ℝ} (hε : 0 ≤ ε)
    (hpinsker : 2 * tv ^ 2 ≤ kl) (hkl : kl ≤ 5 * ε ^ 2 / 16) :
    tv ≤ ε := by
  nlinarith [sq_nonneg tv, sq_nonneg (tv - ε)]

section IntegralBridge

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The pointwise cancellation used by relative log-loss fitting. -/
theorem log_ratio_decompose {p q b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < b) :
    Real.log (p / q) = Real.log (p / b) - Real.log (q / b) := by
  rw [Real.log_div hp.ne' hq.ne', Real.log_div hp.ne' hb.ne',
    Real.log_div hq.ne' hb.ne']
  ring

/-- An actual integral identity underlying `kl_oracle`.

When `p` and `q` are densities, the left integral is their KL divergence.
The hypotheses explicitly supply integrability and strict positivity; thus
this statement never silently interprets a divergent real integral as zero.
-/
theorem kl_integral_eq_relativeRisk_add
    (p q b : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hb : ∀ x, 0 < b x)
    (hbase : Integrable (fun x => p x * Real.log (p x / b x)) μ)
    (hloss : Integrable (fun x => p x * relativeLoss q b x) μ) :
    Integrable (fun x => p x * Real.log (p x / q x)) μ ∧
    (∫ x, p x * Real.log (p x / q x) ∂μ) =
      (∫ x, p x * relativeLoss q b x ∂μ) +
        (∫ x, p x * Real.log (p x / b x) ∂μ) := by
  have hid : (fun x => p x * Real.log (p x / q x)) =
      (fun x => p x * relativeLoss q b x + p x * Real.log (p x / b x)) := by
    funext x
    rw [log_ratio_decompose (hp x) (hq x) (hb x)]
    unfold relativeLoss
    ring
  constructor
  · rw [hid]
    exact hloss.add hbase
  · rw [hid, integral_add hloss hbase]

end IntegralBridge

end GMM

end

/-! ## Parameters -/
noncomputable section
/-!
# Scalar parameter estimates for the relative Gaussian argument

The spectral/logarithmic inequality below is proved, as is the arithmetic
converting a degree bound into an exponential error bound. The Gaussian
moment identities and the Hermite approximation theorem themselves are not
assumed as axioms or claimed as established in this file.
-/

namespace GMM.Parameters

/-- A scalar covariance contribution to Gaussian KL, under a relative
lower-eigenvalue bound. Applied with `t` an eigenvalue of `S⁻¹/² Q S⁻¹/²`.
-/
theorem covariance_log_bound {t K : ℝ} (ht : 0 < t) (hK : t⁻¹ ≤ K) :
    t - 1 - Real.log t ≤ K * (t - 1) ^ 2 := by
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  calc
    t - 1 - Real.log t ≤ t - 1 - (1 - t⁻¹) := by linarith
    _ = t⁻¹ * (t - 1) ^ 2 := by field_simp
    _ ≤ K * (t - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hK (sq_nonneg (t - 1))

/-- Summing the scalar estimate yields the covariance/mean part of the
relative KL bound. The equality to Gaussian KL is a separate analytic lemma.
-/
theorem spectral_kl_bound {ι : Type*} [Fintype ι]
    (eigenvalues : ι → ℝ) (K U : ℝ)
    (hpos : ∀ i, 0 < eigenvalues i)
    (hlower : ∀ i, (eigenvalues i)⁻¹ ≤ K) :
    (1 / 2 : ℝ) * ((∑ i, (eigenvalues i - 1 - Real.log (eigenvalues i))) + U ^ 2)
      ≤ (K / 2) * (∑ i, (eigenvalues i - 1) ^ 2) + U ^ 2 / 2 := by
  have hs : (∑ i, (eigenvalues i - 1 - Real.log (eigenvalues i)))
      ≤ K * (∑ i, (eigenvalues i - 1) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => covariance_log_bound (hpos i) (hlower i)
  linarith

/-- The explicit degree threshold from the relative approximation lemma.

This establishes only the scalar exponential bound, not the existence of an
approximating polynomial.
-/
theorem exp_error_le_sq_of_degree {K F U η : ℝ} {D : ℕ}
    (hK : 0 < K) (hη : 0 < η)
    (hD : (15 / 16 : ℝ) * K * F ^ 2 + U ^ 2 / 2 +
      6 * K * Real.log (1 / η) ≤ (D : ℝ) + 1) :
    Real.exp ((5 / 16 : ℝ) * F ^ 2 + U ^ 2 / (6 * K) -
      ((D : ℝ) + 1) / (3 * K)) ≤ η ^ 2 := by
  have hlog : Real.log (1 / η) = -Real.log η := by
    rw [one_div, Real.log_inv]
  rw [hlog] at hD
  have he : (5 / 16 : ℝ) * F ^ 2 + U ^ 2 / (6 * K) -
      ((D : ℝ) + 1) / (3 * K) ≤ 2 * Real.log η := by
    apply (le_of_mul_le_mul_left (a := 3 * K) ?_ (by positivity))
    field_simp
    nlinarith
  calc
    Real.exp ((5 / 16 : ℝ) * F ^ 2 + U ^ 2 / (6 * K) -
        ((D : ℝ) + 1) / (3 * K)) ≤ Real.exp (2 * Real.log η) :=
      Real.exp_le_exp.mpr he
    _ = η ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hη]
      ring

end GMM.Parameters

end

/-! ## Model -/
/-!
# Assembling the actual PSD model into certified densities

An `OrthonormalReferences` value records exactly the reference-feature
properties consumed here. `GMM.AffineHermite.references` constructs this
value from actual whitened, normalized multivariate Hermite polynomials.
-/

noncomputable section

open MeasureTheory

namespace GMM

variable {X J N : Type*} [MeasurableSpace X] [Fintype J] [Fintype N]
  [DecidableEq N] {μ : Measure X}

/-- The feature-system interface, with all integration obligations visible. -/
structure OrthonormalReferences (μ : Measure X) (J N : Type*)
    [Fintype J] [Fintype N] [DecidableEq N] where
  reference : J → Density μ
  feature : J → X → N → ℝ
  products_integrable : ∀ j a b,
    Integrable (fun x => reference j x * feature j x a * feature j x b) μ
  orthonormal : ∀ j a b,
    (∫ x, reference j x * feature j x a * feature j x b ∂μ) =
      if a = b then 1 else 0
  constantIndex : N
  constantFeature : ∀ j x, feature j x constantIndex = 1

/-- The exact feasible PSD set used in the manuscript. -/
structure Feasible (J N : Type*) [Fintype J] [Fintype N] where
  block : J → Matrix N N ℝ
  psd : ∀ j, (block j).PosSemidef
  total_trace : ∑ j, (block j).trace = 1

omit [DecidableEq N] in
theorem Feasible.trace_le_one (A : Feasible J N) (j : J) :
    (A.block j).trace ≤ 1 := by
  classical
  calc
    (A.block j).trace ≤ ∑ i, (A.block i).trace :=
      Finset.single_le_sum (fun i _ => (A.psd i).trace_nonneg) (Finset.mem_univ j)
    _ = 1 := A.total_trace

namespace OrthonormalReferences

variable (R : OrthonormalReferences μ J N)

/-- The unsmoothed PSD polynomial density `r_A`. -/
def rawDensity (A : Feasible J N) : Density μ where
  toFun := PSD.density (fun j => R.reference j) R.feature A.block
  nonneg := PSD.density_nonneg (fun j => (R.reference j).nonneg) A.psd
  integrable := PSD.density_integrable μ _ _ _ R.products_integrable
  mass_one := PSD.integral_density_eq_one μ _ _ _ R.products_integrable
    R.orthonormal A.total_trace

/-- The trace-weighted reference floor `h_A`. -/
def referenceDensity (A : Feasible J N) : Density μ where
  toFun := PSD.referenceMixture (fun j => R.reference j) A.block
  nonneg := PSD.referenceMixture_nonneg (fun j => (R.reference j).nonneg) A.psd
  integrable := PSD.referenceMixture_integrable μ _ _
    (fun j => (R.reference j).integrable)
  mass_one := PSD.integral_referenceMixture_eq_one μ _ _
    (fun j => (R.reference j).integrable) (fun j => (R.reference j).mass_one)
    A.total_trace

/-- The fixed normalized feature envelope `b`. -/
def envelopeDensity [Nonempty J] [Nonempty N] : Density μ where
  toFun := PSD.background (fun j => R.reference j) R.feature
  nonneg := PSD.background_nonneg (fun j => (R.reference j).nonneg)
  integrable := PSD.background_integrable μ _ _ R.products_integrable
  mass_one := PSD.integral_background_eq_one μ _ _ R.products_integrable R.orthonormal

/-- The draft's complete smoothed PSD expression, certified as a density. -/
def fittedDensity [Nonempty J] [Nonempty N] (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) : Density μ :=
  smoothedDensity γ hγ hγ' (R.rawDensity A) (R.referenceDensity A) R.envelopeDensity

theorem fittedDensity_formula [Nonempty J] [Nonempty N] (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (x : X) :
    R.fittedDensity A γ hγ hγ' x =
      (1 - 2 * γ) * PSD.density (fun j => R.reference j) R.feature A.block x +
      γ * PSD.referenceMixture (fun j => R.reference j) A.block x +
      γ * PSD.background (fun j => R.reference j) R.feature x := rfl

/-- Each reference's constant feature gives pointwise squared feature norm ≥ 1. -/
theorem one_le_feature_sq_sum (j : J) (x : X) :
    1 ≤ ∑ a, (R.feature j x a) ^ 2 := by
  calc
    1 = (R.feature j x R.constantIndex) ^ 2 := by rw [R.constantFeature]; norm_num
    _ ≤ ∑ a, (R.feature j x a) ^ 2 :=
      Finset.single_le_sum (fun a _ => sq_nonneg (R.feature j x a))
        (Finset.mem_univ R.constantIndex)

theorem envelopeDensity_pos [Nonempty J] [Nonempty N]
    (hpos : ∀ j x, 0 < R.reference j x) (x : X) :
    0 < R.envelopeDensity x := by
  change 0 < PSD.background (fun j => R.reference j) R.feature x
  rw [PSD.background_eq]
  have hJ : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  apply mul_pos (inv_pos.mpr (mul_pos hJ hN))
  exact Finset.sum_pos (fun j _ => mul_pos (hpos j x)
    (lt_of_lt_of_le zero_lt_one (R.one_le_feature_sq_sum j x))) Finset.univ_nonempty

theorem fittedDensity_pos [Nonempty J] [Nonempty N] (A : Feasible J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (hpos : ∀ j x, 0 < R.reference j x) (x : X) :
    0 < R.fittedDensity A γ hγ.le hγ' x := by
  exact smooth_pos hγ hγ' (R.rawDensity A).nonneg
    (R.referenceDensity A).nonneg (R.envelopeDensity_pos hpos) x

theorem envelope_scaled [Nonempty J] [Nonempty N] (x : X) :
    ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) * R.envelopeDensity x =
      ∑ j, R.reference j x * ∑ a, (R.feature j x a) ^ 2 := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) *
    PSD.background (fun j => R.reference j) R.feature x = _
  rw [PSD.background_eq, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hJ hN), one_mul]

/-- The actual PSD model lies beneath the fixed envelope. -/
theorem rawDensity_le_envelope [Nonempty J] [Nonempty N] (A : Feasible J N)
    (x : X) : R.rawDensity A x ≤
      ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) * R.envelopeDensity x := by
  rw [R.envelope_scaled]
  change (∑ j, PSD.component (fun x => R.reference j x) (R.feature j) (A.block j) x) ≤ _
  apply Finset.sum_le_sum
  intro j _
  have hs : 0 ≤ ∑ a, (R.feature j x a) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hq := PSD.quadratic_le_trace_mul (A.psd j) (R.feature j x)
  have hq' : PSD.quadratic (A.block j) (R.feature j x) ≤
      ∑ a, (R.feature j x a) ^ 2 := by
    have ht := mul_le_mul_of_nonneg_right (A.trace_le_one j) hs
    linarith
  exact mul_le_mul_of_nonneg_left hq' ((R.reference j).nonneg x)

theorem referenceDensity_le_envelope [Nonempty J] [Nonempty N] (A : Feasible J N)
    (x : X) : R.referenceDensity A x ≤
      ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) * R.envelopeDensity x := by
  rw [R.envelope_scaled]
  change (∑ j, (A.block j).trace * R.reference j x) ≤ _
  apply Finset.sum_le_sum
  intro j _
  have ht := mul_le_mul_of_nonneg_right (A.trace_le_one j) ((R.reference j).nonneg x)
  have hf := mul_le_mul_of_nonneg_left (R.one_le_feature_sq_sum j x)
    ((R.reference j).nonneg x)
  linarith

/-- Full bounded-loss conclusion for the PSD model, without a condition-number
assumption on the target or the references. -/
theorem fitted_relativeLoss_bounds [Nonempty J] [Nonempty N] (A : Feasible J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (hpos : ∀ j x, 0 < R.reference j x) (x : X) :
    -Real.log ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) ≤
      relativeLoss (R.fittedDensity A γ hγ.le hγ') R.envelopeDensity x ∧
    relativeLoss (R.fittedDensity A γ hγ.le hγ') R.envelopeDensity x ≤
      Real.log (1 / γ) := by
  have hJ : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card J))
  have hN : (1 : ℝ) ≤ Fintype.card N := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card N))
  have hM : (1 : ℝ) ≤ (Fintype.card J : ℝ) * (Fintype.card N : ℝ) := by
    nlinarith
  apply relativeLoss_bounds hγ (R.envelopeDensity_pos hpos)
  · exact smooth_ge_floor hγ.le hγ' (R.rawDensity A).nonneg
      (R.referenceDensity A).nonneg
  · exact smooth_le_envelope hγ.le hγ' hM R.envelopeDensity.nonneg
      (R.rawDensity_le_envelope A) (R.referenceDensity_le_envelope A)

end OrthonormalReferences

end GMM

end

/-! ## Witness -/
/-!
# The grouped PSD witness and mixture square-root errors

The witness is constructed from actual coefficient vectors and a matching of
components to references. Its feasibility and density identity are proved,
not postulated. Gaussian/Hermite approximation is a separate input: this file
explains how component approximation certificates combine into a model
certificate.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace GMM.Witness

variable {X I J N : Type*} [Fintype I] [Fintype J] [Fintype N]

/-- Squared Euclidean norm of polynomial coefficients. -/
def energy (c : N → ℝ) : ℝ := ∑ a, (c a) ^ 2

/-- The polynomial represented in a supplied finite feature vector. -/
def expansion (c v : N → ℝ) : ℝ := ∑ a, c a * v a

theorem energy_nonneg (c : N → ℝ) : 0 ≤ energy c :=
  Finset.sum_nonneg fun a _ => sq_nonneg (c a)

theorem energy_pos {c : N → ℝ} (hc : c ≠ 0) : 0 < energy c := by
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
    by_contra! h
    apply hc
    ext a
    exact h a
  exact Finset.sum_pos' (fun a _ => sq_nonneg (c a))
    ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩

/-- The normalized rank-one coefficient matrix `ccᵀ / ‖c‖₂²`. -/
def normalizedBlock (c : N → ℝ) : Matrix N N ℝ :=
  (energy c)⁻¹ • PSD.rankOne c

theorem normalizedBlock_posSemidef (c : N → ℝ) :
    (normalizedBlock c).PosSemidef :=
  (PSD.rankOne_posSemidef c).smul (inv_nonneg.mpr (energy_nonneg c))

theorem trace_normalizedBlock {c : N → ℝ} (hc : c ≠ 0) :
    (normalizedBlock c).trace = 1 := by
  simp only [normalizedBlock, Matrix.trace_smul, PSD.trace_rankOne, smul_eq_mul]
  exact inv_mul_cancel₀ (energy_pos hc).ne'

theorem quadratic_smul (t : ℝ) (A : Matrix N N ℝ) (v : N → ℝ) :
    PSD.quadratic (t • A) v = t * PSD.quadratic A v := by
  simp only [PSD.quadratic, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem quadratic_normalizedBlock (c v : N → ℝ) :
    PSD.quadratic (normalizedBlock c) v = (expansion c v) ^ 2 / energy c := by
  rw [normalizedBlock, quadratic_smul, PSD.quadratic_rankOne]
  simp only [expansion, div_eq_mul_inv]
  ring

/-- Group each weighted normalized square into its matched reference block. -/
def blocks [DecidableEq J] (w : I → ℝ) (matchRef : I → J)
    (c : I → N → ℝ) (j : J) : Matrix N N ℝ :=
  ∑ i, if matchRef i = j then w i • normalizedBlock (c i) else 0

omit [Fintype J] in
theorem blocks_formula [DecidableEq J] (w : I → ℝ) (matchRef : I → J)
    (c : I → N → ℝ) (j : J) :
    blocks w matchRef c j =
      ∑ i, if matchRef i = j then (w i / energy (c i)) • PSD.rankOne (c i) else 0 := by
  simp only [blocks, normalizedBlock, smul_smul, div_eq_mul_inv]

omit [Fintype J] in
theorem blocks_posSemidef [DecidableEq J] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (matchRef : I → J) (c : I → N → ℝ) (j : J) :
    (blocks w matchRef c j).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  split_ifs
  · exact (normalizedBlock_posSemidef (c i)).smul (hw i)
  · exact Matrix.PosSemidef.zero

omit [Fintype J] in
/-- The trace of one block is exactly the total weight assigned to that reference. -/
theorem trace_blocks [DecidableEq J] (w : I → ℝ) (matchRef : I → J)
    (c : I → N → ℝ) (hc : ∀ i, c i ≠ 0) (j : J) :
    (blocks w matchRef c j).trace = ∑ i, if matchRef i = j then w i else 0 := by
  rw [blocks, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rw [Matrix.trace_smul, trace_normalizedBlock (hc i), smul_eq_mul, mul_one]
  · exact Matrix.trace_zero N ℝ

theorem total_trace_blocks [DecidableEq J] (w : I → ℝ) (matchRef : I → J)
    (c : I → N → ℝ) (hc : ∀ i, c i ≠ 0) :
    (∑ j, (blocks w matchRef c j).trace) = ∑ i, w i := by
  simp_rw [trace_blocks w matchRef c hc]
  rw [Finset.sum_comm]
  simp

/-- The actual feasible PSD witness, built from weights, matching, and nonzero coefficients. -/
def feasible [DecidableEq J] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (matchRef : I → J) (c : I → N → ℝ)
    (hc : ∀ i, c i ≠ 0) : Feasible J N where
  block := blocks w matchRef c
  psd := blocks_posSemidef hw matchRef c
  total_trace := (total_trace_blocks w matchRef c hc).trans hsum

omit [Fintype J] in
theorem quadratic_blocks [DecidableEq J] (w : I → ℝ) (matchRef : I → J)
    (c : I → N → ℝ) (j : J) (v : N → ℝ) :
    PSD.quadratic (blocks w matchRef c j) v =
      ∑ i, if matchRef i = j then w i * (expansion (c i) v) ^ 2 / energy (c i)
        else 0 := by
  rw [blocks, PSD.quadratic, Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · change PSD.quadratic (w i • normalizedBlock (c i)) v = _
    rw [quadratic_smul, quadratic_normalizedBlock]
    ring
  · simp

/-- Exact density represented by the grouped witness. -/
theorem density_blocks [DecidableEq J] (w : I → ℝ) (matchRef : I → J)
    (c : I → N → ℝ) (h : J → X → ℝ) (v : J → X → N → ℝ) (x : X) :
    PSD.density h v (blocks w matchRef c) x =
      ∑ i, w i * (h (matchRef i) x * (expansion (c i) (v (matchRef i) x)) ^ 2 /
        energy (c i)) := by
  simp only [PSD.density, PSD.component, quadratic_blocks, Finset.mul_sum, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

section Densities

variable [MeasurableSpace X] [DecidableEq N] {μ : Measure X}

/-- A finite same-weight mixture of certified densities. -/
def mixture (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (p : I → Density μ) : Density μ where
  toFun := fun x => ∑ i, w i * p i x
  nonneg := fun x => Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((p i).nonneg x)
  integrable := integrable_finsetSum _ fun i _ => (p i).integrable.const_mul (w i)
  mass_one := by
    rw [integral_finsetSum _ (fun i _ => (p i).integrable.const_mul (w i))]
    simp only [integral_const_mul, Density.mass_one, mul_one]
    exact hsum

/-- Squared Hellinger distance without the factor one half. -/
def hellingerSq (p q : Density μ) : ℝ :=
  ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ

theorem sqrt_sub_sq_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a + b := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Integrability follows from the density hypotheses, by domination by `p+q`. -/
theorem hellinger_integrable (p q : Density μ) :
    Integrable (fun x => (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) μ := by
  apply (p.integrable.add q.integrable).mono'
  · exact ((p.integrable.aestronglyMeasurable.aemeasurable.sqrt).sub
      (q.integrable.aestronglyMeasurable.aemeasurable.sqrt)).pow_const 2 |>.aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sqrt_sub_sq_le_add (p.nonneg x) (q.nonneg x)

theorem hellingerSq_nonneg (p q : Density μ) : 0 ≤ hellingerSq p q :=
  integral_nonneg fun _ => sq_nonneg _

theorem hellingerSq_comm (p q : Density μ) : hellingerSq p q = hellingerSq q p := by
  unfold hellingerSq
  congr 1
  funext x
  ring

/-- Pointwise joint convexity, proved by finite Cauchy--Schwarz.

The weights need only be nonnegative: homogeneity makes normalization unnecessary
for this pointwise inequality. -/
theorem hellinger_mixture_pointwise (w a b : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (Real.sqrt (∑ i, w i * a i) - Real.sqrt (∑ i, w i * b i)) ^ 2 ≤
      ∑ i, w i * (Real.sqrt (a i) - Real.sqrt (b i)) ^ 2 := by
  have hwa : ∀ i, 0 ≤ w i * a i := fun i => mul_nonneg (hw i) (ha i)
  have hwb : ∀ i, 0 ≤ w i * b i := fun i => mul_nonneg (hw i) (hb i)
  have hA : 0 ≤ ∑ i, w i * a i := Finset.sum_nonneg fun i _ => hwa i
  have hB : 0 ≤ ∑ i, w i * b i := Finset.sum_nonneg fun i _ => hwb i
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ hwa hwb
  have hs : (∑ i, Real.sqrt (w i * a i) * Real.sqrt (w i * b i)) =
      ∑ i, w i * Real.sqrt (a i) * Real.sqrt (b i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.sqrt_mul (hw i), Real.sqrt_mul (hw i)]
    calc
      (Real.sqrt (w i) * Real.sqrt (a i)) * (Real.sqrt (w i) * Real.sqrt (b i)) =
          (Real.sqrt (w i)) ^ 2 * (Real.sqrt (a i) * Real.sqrt (b i)) := by ring
      _ = w i * Real.sqrt (a i) * Real.sqrt (b i) := by
        rw [Real.sq_sqrt (hw i)]
        ring
  rw [hs] at hcs
  have heach (i : I) : w i * (Real.sqrt (a i) - Real.sqrt (b i)) ^ 2 =
      w i * a i + w i * b i - 2 * (w i * Real.sqrt (a i) * Real.sqrt (b i)) := by
    rw [sub_sq, Real.sq_sqrt (ha i), Real.sq_sqrt (hb i)]
    ring
  simp_rw [heach]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

/-- Joint convexity of unhalved squared Hellinger distance for finite mixtures. -/
theorem hellingerSq_mixture_le (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (p q : I → Density μ) :
    hellingerSq (mixture w hw hsum p) (mixture w hw hsum q) ≤
      ∑ i, w i * hellingerSq (p i) (q i) := by
  have hright : Integrable
      (fun x => ∑ i, w i * (Real.sqrt (p i x) - Real.sqrt (q i x)) ^ 2) μ :=
    integrable_finsetSum _ fun i _ => (hellinger_integrable (p i) (q i)).const_mul (w i)
  calc
    hellingerSq (mixture w hw hsum p) (mixture w hw hsum q) ≤
        ∫ x, ∑ i, w i * (Real.sqrt (p i x) - Real.sqrt (q i x)) ^ 2 ∂μ := by
      apply integral_mono (hellinger_integrable _ _) hright
      intro x
      exact hellinger_mixture_pointwise w (fun i => p i x) (fun i => q i x) hw
        (fun i => (p i).nonneg x) (fun i => (q i).nonneg x)
    _ = ∑ i, w i * hellingerSq (p i) (q i) := by
      rw [integral_finsetSum _ (fun i _ =>
        (hellinger_integrable (p i) (q i)).const_mul (w i))]
      simp only [integral_const_mul, hellingerSq]

/-- One reference-weighted, normalized squared polynomial. -/
def polynomialDensity (R : OrthonormalReferences μ J N) (j : J)
    (c : N → ℝ) (hc : c ≠ 0) : Density μ where
  toFun := PSD.component (fun x => R.reference j x) (R.feature j) (normalizedBlock c)
  nonneg := PSD.component_nonneg (R.reference j).nonneg (normalizedBlock_posSemidef c)
  integrable := PSD.component_integrable μ _ _ _ (R.products_integrable j)
  mass_one := (PSD.integral_component_eq_trace μ _ _ _ (R.products_integrable j)
    (R.orthonormal j)).trans (trace_normalizedBlock hc)

theorem polynomialDensity_formula (R : OrthonormalReferences μ J N) (j : J)
    (c : N → ℝ) (hc : c ≠ 0) (x : X) :
    polynomialDensity R j c hc x =
      R.reference j x * (expansion c (R.feature j x)) ^ 2 / energy c := by
  change PSD.component _ _ _ x = _
  rw [PSD.component, quadratic_normalizedBlock]
  ring

theorem rawDensity_witness_formula [DecidableEq J] (R : OrthonormalReferences μ J N)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (matchRef : I → J) (c : I → N → ℝ) (hc : ∀ i, c i ≠ 0) (x : X) :
    R.rawDensity (feasible w hw hsum matchRef c hc) x =
      ∑ i, w i * polynomialDensity R (matchRef i) (c i) (hc i) x := by
  change PSD.density _ _ (blocks w matchRef c) x = _
  rw [density_blocks]
  simp_rw [polynomialDensity_formula]

/-- The ambient square-root approximant associated with a reference and coefficients. -/
def weightedExpansion (R : OrthonormalReferences μ J N) (j : J)
    (c : N → ℝ) (x : X) : ℝ :=
  Real.sqrt (R.reference j x) * expansion c (R.feature j x)

theorem weightedExpansion_sq (R : OrthonormalReferences μ J N) (j : J)
    (c : N → ℝ) (x : X) :
    (weightedExpansion R j c x) ^ 2 =
      PSD.component (fun x => R.reference j x) (R.feature j) (PSD.rankOne c) x := by
  simp only [weightedExpansion, mul_pow, Real.sq_sqrt ((R.reference j).nonneg x),
    PSD.component, PSD.quadratic_rankOne, expansion]

/-- The constant feature makes `h P_c` integrable even before individual features
are separately known to be measurable. -/
theorem reference_mul_expansion_integrable (R : OrthonormalReferences μ J N)
    (j : J) (c : N → ℝ) :
    Integrable (fun x => R.reference j x * expansion c (R.feature j x)) μ := by
  have hlin (a : N) : Integrable (fun x => R.reference j x * R.feature j x a) μ := by
    simpa only [R.constantFeature, mul_one] using
      R.products_integrable j a R.constantIndex
  have hsum := integrable_finsetSum Finset.univ (fun a _ => (hlin a).const_mul (c a))
  convert hsum using 1
  funext x
  simp only [expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem weightedExpansion_memLp (R : OrthonormalReferences μ J N) (j : J)
    (c : N → ℝ) : MemLp (weightedExpansion R j c) 2 μ := by
  have heq : weightedExpansion R j c = fun x =>
      (R.reference j x * expansion c (R.feature j x)) / Real.sqrt (R.reference j x) := by
    funext x
    by_cases hh : R.reference j x = 0
    · simp [weightedExpansion, hh]
    · have hs : Real.sqrt (R.reference j x) ≠ 0 :=
        (Real.sqrt_pos.2 (lt_of_le_of_ne ((R.reference j).nonneg x) (Ne.symm hh))).ne'
      apply (eq_div_iff hs).2
      change (Real.sqrt (R.reference j x) * expansion c (R.feature j x)) *
        Real.sqrt (R.reference j x) = _
      calc
        _ = (Real.sqrt (R.reference j x)) ^ 2 * expansion c (R.feature j x) := by ring
        _ = _ := by rw [Real.sq_sqrt ((R.reference j).nonneg x)]
  have hm : AEStronglyMeasurable (weightedExpansion R j c) μ := by
    rw [heq]
    exact ((reference_mul_expansion_integrable R j c).aestronglyMeasurable.aemeasurable.div
      (R.reference j).integrable.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  simp_rw [weightedExpansion_sq]
  exact PSD.component_integrable μ _ _ _ (R.products_integrable j)

theorem integral_weightedExpansion_sq (R : OrthonormalReferences μ J N)
    (j : J) (c : N → ℝ) :
    (∫ x, (weightedExpansion R j c x) ^ 2 ∂μ) = energy c := by
  simp_rw [weightedExpansion_sq]
  rw [PSD.integral_component_eq_trace μ _ _ _ (R.products_integrable j) (R.orthonormal j),
    PSD.trace_rankOne]
  rfl

theorem sqrtDensity_memLp (p : Density μ) : MemLp (fun x => Real.sqrt (p x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    p.integrable.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
  simpa only [Real.sq_sqrt (p.nonneg _)] using p.integrable

theorem integral_sqrtDensity_sq (p : Density μ) :
    (∫ x, (Real.sqrt (p x)) ^ 2 ∂μ) = 1 := by
  simpa only [Real.sq_sqrt (p.nonneg _)] using p.mass_one

/-- A square-root approximation with error strictly below one cannot have zero coefficients. -/
theorem coefficients_ne_zero_of_approximation (R : OrthonormalReferences μ J N)
    (j : J) (c : N → ℝ) (p : Density μ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1)
    (herror : (∫ x, (weightedExpansion R j c x - Real.sqrt (p x)) ^ 2 ∂μ) ≤ η ^ 2) :
    c ≠ 0 := by
  have hηsq : η ^ 2 < 1 := by nlinarith
  have hmass := SquareRoot.integral_sq_pos_of_approximation
    (weightedExpansion_memLp R j c) (sqrtDensity_memLp p) (integral_sqrtDensity_sq p)
    (herror.trans_lt hηsq)
  rw [integral_weightedExpansion_sq] at hmass
  intro hc
  simp [hc, energy] at hmass

/-- Component approximation is converted into Hellinger error for the actual
normalized PSD polynomial density. -/
theorem hellingerSq_polynomialDensity_le (R : OrthonormalReferences μ J N)
    (j : J) (c : N → ℝ) (hc : c ≠ 0) (p : Density μ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1)
    (herror : (∫ x, (weightedExpansion R j c x - Real.sqrt (p x)) ^ 2 ∂μ) ≤ η ^ 2) :
    hellingerSq p (polynomialDensity R j c hc) ≤ 2 * η ^ 2 := by
  have hcert := SquareRoot.normalized_square_density_certificate
    (weightedExpansion_memLp R j c) (sqrtDensity_memLp p)
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (p x))
    (integral_sqrtDensity_sq p) hη0 hη herror
  rw [hellingerSq_comm]
  unfold hellingerSq
  convert hcert.2.2 using 1
  congr 1
  funext x
  rw [integral_weightedExpansion_sq, weightedExpansion_sq]
  simp only [PSD.component, PSD.quadratic_rankOne, polynomialDensity_formula, expansion]

/-- Pointwise change from the reference-weighted ratio error to an ambient `L²` error. -/
theorem weighted_ratio_error_eq {h g P : ℝ} (hh : 0 < h) (hg : 0 ≤ g) :
    (Real.sqrt h * P - Real.sqrt g) ^ 2 =
      h * (P - Real.sqrt (g / h)) ^ 2 := by
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  have hcancel : Real.sqrt h * Real.sqrt (g / h) = Real.sqrt g := by
    rw [Real.sqrt_div hg, mul_div_cancel₀ _ hs]
  calc
    _ = (Real.sqrt h * (P - Real.sqrt (g / h))) ^ 2 := by rw [mul_sub, hcancel]
    _ = h * (P - Real.sqrt (g / h)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hh.le]

theorem integral_ratio_error_eq (R : OrthonormalReferences μ J N)
    (j : J) (c : N → ℝ) (p : Density μ)
    (hpos : ∀ x, 0 < R.reference j x) :
    (∫ x, (weightedExpansion R j c x - Real.sqrt (p x)) ^ 2 ∂μ) =
      ∫ x, R.reference j x *
        (expansion c (R.feature j x) - Real.sqrt (p x / R.reference j x)) ^ 2 ∂μ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => weighted_ratio_error_eq (hpos x) (p.nonneg x)

/-- The component bound in exactly the paper's reference-weighted ratio form. -/
theorem hellingerSq_polynomialDensity_le_of_ratio (R : OrthonormalReferences μ J N)
    (j : J) (c : N → ℝ) (hc : c ≠ 0) (p : Density μ)
    (hpos : ∀ x, 0 < R.reference j x) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    (herror : (∫ x, R.reference j x *
      (expansion c (R.feature j x) - Real.sqrt (p x / R.reference j x)) ^ 2 ∂μ) ≤ η ^ 2) :
    hellingerSq p (polynomialDensity R j c hc) ≤ 2 * η ^ 2 := by
  apply hellingerSq_polynomialDensity_le R j c hc p hη0 hη
  rw [integral_ratio_error_eq R j c p hpos]
  exact herror

/-- Combine component square-root approximations into the actual grouped PSD model.
The error is the weighted sum of the individual squared errors. -/
theorem hellingerSq_rawDensity_witness_le [DecidableEq J]
    (R : OrthonormalReferences μ J N) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (matchRef : I → J) (c : I → N → ℝ)
    (hc : ∀ i, c i ≠ 0) (p : I → Density μ) (η : I → ℝ)
    (hη0 : ∀ i, 0 ≤ η i) (hη : ∀ i, η i < 1)
    (hpos : ∀ i x, 0 < R.reference (matchRef i) x)
    (herror : ∀ i, (∫ x, R.reference (matchRef i) x *
      (expansion (c i) (R.feature (matchRef i) x) -
        Real.sqrt (p i x / R.reference (matchRef i) x)) ^ 2 ∂μ) ≤ (η i) ^ 2) :
    hellingerSq (mixture w hw hsum p) (R.rawDensity (feasible w hw hsum matchRef c hc)) ≤
      ∑ i, w i * (2 * (η i) ^ 2) := by
  let q : I → Density μ := fun i => polynomialDensity R (matchRef i) (c i) (hc i)
  have hmodel : hellingerSq (mixture w hw hsum p)
      (R.rawDensity (feasible w hw hsum matchRef c hc)) =
      hellingerSq (mixture w hw hsum p) (mixture w hw hsum q) := by
    unfold hellingerSq
    apply integral_congr_ae
    filter_upwards [] with x
    rw [rawDensity_witness_formula]
    rfl
  rw [hmodel]
  calc
    hellingerSq (mixture w hw hsum p) (mixture w hw hsum q) ≤
        ∑ i, w i * hellingerSq (p i) (q i) := hellingerSq_mixture_le w hw hsum p q
    _ ≤ ∑ i, w i * (2 * (η i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (hellingerSq_polynomialDensity_le_of_ratio R (matchRef i) (c i) (hc i) (p i)
          (hpos i) (hη0 i) (hη i) (herror i)) (hw i)

/-- Complete witness theorem from the paper's component approximation hypothesis.

No nonzero-coefficient assumption is needed: error below one proves it. The
existential witness is exactly the grouped normalized rank-one construction.
The only remaining approximation input is the displayed reference-weighted
integral inequality, which the Gaussian polynomial-approximation theorem must
supply. -/
theorem exists_feasible_hellingerSq_le [DecidableEq J]
    (R : OrthonormalReferences μ J N) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (matchRef : I → J) (c : I → N → ℝ)
    (p : I → Density μ) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    (hpos : ∀ i x, 0 < R.reference (matchRef i) x)
    (herror : ∀ i, (∫ x, R.reference (matchRef i) x *
      (expansion (c i) (R.feature (matchRef i) x) -
        Real.sqrt (p i x / R.reference (matchRef i) x)) ^ 2 ∂μ) ≤ η ^ 2) :
    ∃ A : Feasible J N, (∀ j, A.block j = blocks w matchRef c j) ∧
      hellingerSq (mixture w hw hsum p) (R.rawDensity A) ≤ 2 * η ^ 2 := by
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    apply coefficients_ne_zero_of_approximation R (matchRef i) (c i) (p i) hη0 hη
    rw [integral_ratio_error_eq R (matchRef i) (c i) (p i) (hpos i)]
    exact herror i
  refine ⟨feasible w hw hsum matchRef c hc, fun _ => rfl, ?_⟩
  calc
    hellingerSq (mixture w hw hsum p) (R.rawDensity (feasible w hw hsum matchRef c hc)) ≤
        ∑ i, w i * (2 * η ^ 2) :=
      hellingerSq_rawDensity_witness_le R w hw hsum matchRef c hc p (fun _ => η)
        (fun _ => hη0) (fun _ => hη) hpos herror
    _ = 2 * η ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]

end Densities

end GMM.Witness

namespace GMM.Density

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The probability measure represented by a certified density. -/
def toMeasure (p : Density μ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (p x))

instance isProbabilityMeasure_toMeasure (p : Density μ) : IsProbabilityMeasure p.toMeasure where
  measure_univ := by
    rw [toMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal p.integrable
      (Filter.Eventually.of_forall p.nonneg), p.mass_one]
    simp

theorem toMeasure_absolutelyContinuous (p : Density μ) : p.toMeasure ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- The weighted integral formula holds for arbitrary real integrands; the
underlying Bochner convention also agrees when the integrand is not integrable. -/
theorem integral_toMeasure (p : Density μ) (f : X → ℝ) :
    (∫ x, f x ∂p.toMeasure) = ∫ x, p x * f x ∂μ := by
  rw [toMeasure, integral_withDensity_eq_integral_toReal_smul₀
    p.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p.nonneg _), smul_eq_mul]

/-- Integrability under the represented probability measure is precisely
integrability of the weighted integrand under the base measure. -/
theorem integrable_toMeasure_iff (p : Density μ) (f : X → ℝ) :
    Integrable f p.toMeasure ↔ Integrable (fun x => p x * f x) μ := by
  rw [toMeasure, integrable_withDensity_iff_integrable_smul₀'
    p.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p.nonneg _), smul_eq_mul]

theorem integral_toMeasure_div (p : Density μ) (hpos : ∀ x, 0 < p x)
    (f : X → ℝ) : (∫ x, f x / p x ∂p.toMeasure) = ∫ x, f x ∂μ := by
  rw [integral_toMeasure]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => mul_div_cancel₀ (f x) (hpos x).ne'

theorem integrable_toMeasure_div_iff (p : Density μ) (hpos : ∀ x, 0 < p x)
    (f : X → ℝ) :
    Integrable (fun x => f x / p x) p.toMeasure ↔ Integrable f μ := by
  rw [integrable_toMeasure_iff]
  have heq : (fun x => p x * (f x / p x)) = f := by
    funext x
    exact mul_div_cancel₀ (f x) (hpos x).ne'
  rw [heq]

theorem sqrt_ratio_memLp (p q : Density μ) (hq : ∀ x, 0 < q x) :
    MemLp (fun x => Real.sqrt (p x / q x)) 2 q.toMeasure := by
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (p x / q x)) q.toMeasure :=
    ((p.integrable.aestronglyMeasurable.aemeasurable.div
      q.integrable.aestronglyMeasurable.aemeasurable).sqrt.mono_ac
      q.toMeasure_absolutelyContinuous).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have hi : Integrable (fun x => p x / q x) q.toMeasure :=
    (q.integrable_toMeasure_div_iff hq p).2 p.integrable
  simpa only [Real.sq_sqrt (div_nonneg (p.nonneg _) (q.nonneg _))] using hi

theorem integral_sqrt_ratio_sq (p q : Density μ) (hq : ∀ x, 0 < q x) :
    (∫ x, (Real.sqrt (p x / q x)) ^ 2 ∂q.toMeasure) = 1 := by
  simp only [Real.sq_sqrt (div_nonneg (p.nonneg _) (q.nonneg _))]
  rw [q.integral_toMeasure_div hq p, p.mass_one]

end GMM.Density

namespace GMM.Witness

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Hellinger error as the squared ratio error under the target measure. -/
theorem hellingerSq_eq_integral_ratio (p q : Density μ) (hq : ∀ x, 0 < q x) :
    hellingerSq p q =
      ∫ x, (1 - Real.sqrt (p x / q x)) ^ 2 ∂q.toMeasure := by
  rw [q.integral_toMeasure]
  unfold hellingerSq
  apply integral_congr_ae
  filter_upwards [] with x
  have heq := weighted_ratio_error_eq (P := 1) (hq x) (p.nonneg x)
  calc
    _ = (Real.sqrt (q x) - Real.sqrt (p x)) ^ 2 := by ring
    _ = _ := by simpa only [mul_one] using heq

end GMM.Witness

end

/-! ## LogMixture -/
noncomputable section

open MeasureTheory

namespace GMM.LogMixture

variable {I : Type*} [Fintype I]

/-- The positive part of a logarithm. Positivity of its argument is required
where it represents a density ratio. -/
def positiveLog (t : ℝ) : ℝ := max 0 (Real.log t)

theorem weighted_square_le (w z : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (∑ i, w i * z i) ^ 2 ≤ ∑ i, w i * (z i) ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := Finset.univ) (r := fun i => w i * z i)
    (f := w) (g := fun i => w i * (z i) ^ 2)
    (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => by nlinarith)
  simpa only [hsum, one_mul] using h

/-- Jensen followed by weighted Cauchy--Schwarz; this is the finite
positive-log second-moment contraction needed by the mixture proof. -/
theorem positive_log_inv_average_sq_le (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ht : ∀ i, 0 < t i) :
    positiveLog ((∑ i, w i * t i)⁻¹) ^ 2 ≤
      ∑ i, w i * positiveLog ((t i)⁻¹) ^ 2 := by
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := t)
    (fun i _ => hw i) hsum (fun i _ => ht i)
  simp only [smul_eq_mul] at hj
  have hnonneg : 0 ≤ ∑ i, w i * max 0 (-Real.log (t i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_left _ _)
  have hlin : -Real.log (∑ i, w i * t i) ≤
      ∑ i, w i * max 0 (-Real.log (t i)) := by
    calc
      -Real.log (∑ i, w i * t i) ≤ -(∑ i, w i * Real.log (t i)) := neg_le_neg hj
      _ = ∑ i, w i * (-Real.log (t i)) := by simp [Finset.sum_neg_distrib]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i)
  have hm : max 0 (-Real.log (∑ i, w i * t i)) ≤
      ∑ i, w i * max 0 (-Real.log (t i)) := max_le hnonneg hlin
  have hs := weighted_square_le w (fun i => max 0 (-Real.log (t i))) hw hsum
  simp only [positiveLog, Real.log_inv]
  nlinarith [le_max_left 0 (-Real.log (∑ i, w i * t i))]

theorem weighted_positive_sum (w g : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hg : ∀ i, 0 < g i) : 0 < ∑ i, w i * g i := by
  have hex : ∃ i, 0 < w i := by
    by_contra! hn
    have hz : (∑ i, w i) ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    linarith
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (mul_pos hi (hg i))
    (Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hg j).le) (Finset.mem_univ i))

/-- Pointwise positive-log second-moment inequality for mixtures with the
same weights. Component and reference values are strictly positive. -/
theorem mixture_positive_log_sq_pointwise (w g h : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) :
    (∑ i, w i * g i) * positiveLog ((∑ i, w i * g i) / (∑ i, w i * h i)) ^ 2 ≤
      ∑ i, w i * g i * positiveLog (g i / h i) ^ 2 := by
  let P : ℝ := ∑ i, w i * g i
  let H : ℝ := ∑ i, w i * h i
  have hP : 0 < P := weighted_positive_sum w g hw hsum hg
  let π : I → ℝ := fun i => w i * g i / P
  have hπ : ∀ i, 0 ≤ π i := fun i => div_nonneg (mul_nonneg (hw i) (hg i).le) hP.le
  have hπsum : ∑ i, π i = 1 := by
    dsimp [π]
    rw [← Finset.sum_div]
    exact div_self hP.ne'
  have havg : (∑ i, π i * (h i / g i)) = H / P := by
    calc
      (∑ i, π i * (h i / g i)) = ∑ i, w i * h i / P := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [π]
        field_simp [(hg i).ne']
      _ = H / P := (Finset.sum_div _ _ _).symm
  have hj := positive_log_inv_average_sq_le π (fun i => h i / g i)
    hπ hπsum (fun i => div_pos (hh i) (hg i))
  rw [havg] at hj
  simp only [inv_div] at hj
  have hm := mul_le_mul_of_nonneg_left hj hP.le
  change P * positiveLog (P / H) ^ 2 ≤ _
  calc
    P * positiveLog (P / H) ^ 2 ≤ P * (∑ i, π i * positiveLog (g i / h i) ^ 2) := hm
    _ = ∑ i, w i * g i * positiveLog (g i / h i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [π]
      field_simp

section Integration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The full mixture log-moment bound, including integrability of its left
side. The component log moments are the inputs; the mixture log moment is
derived, not assumed. -/
theorem mixture_positive_log_sq_integral
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (g h : I → Density μ)
    (hg : ∀ i x, 0 < g i x) (hh : ∀ i x, 0 < h i x)
    (hlog : ∀ i, Integrable (fun x => g i x * positiveLog (g i x / h i x) ^ 2) μ) :
    Integrable (fun x => (∑ i, w i * g i x) *
      positiveLog ((∑ i, w i * g i x) / (∑ i, w i * h i x)) ^ 2) μ ∧
    (∫ x, (∑ i, w i * g i x) *
      positiveLog ((∑ i, w i * g i x) / (∑ i, w i * h i x)) ^ 2 ∂μ) ≤
      ∑ i, w i * (∫ x, g i x * positiveLog (g i x / h i x) ^ 2 ∂μ) := by
  let P : X → ℝ := fun x => ∑ i, w i * g i x
  let H : X → ℝ := fun x => ∑ i, w i * h i x
  let T : X → ℝ := fun x => ∑ i, w i * (g i x * positiveLog (g i x / h i x) ^ 2)
  have hPi : Integrable P μ :=
    integrable_finsetSum _ fun i _ => (g i).integrable.const_mul (w i)
  have hHi : Integrable H μ :=
    integrable_finsetSum _ fun i _ => (h i).integrable.const_mul (w i)
  have hTi : Integrable T μ :=
    integrable_finsetSum _ fun i _ => (hlog i).const_mul (w i)
  have hm : AEStronglyMeasurable (fun x => P x * positiveLog (P x / H x) ^ 2) μ := by
    exact (hPi.aemeasurable.mul
      ((aemeasurable_const.max (hPi.aemeasurable.div hHi.aemeasurable).log).pow_const 2)).aestronglyMeasurable
  have hnonneg : ∀ x, 0 ≤ P x * positiveLog (P x / H x) ^ 2 := by
    intro x
    exact mul_nonneg (weighted_positive_sum w (fun i => g i x) hw hsum (fun i => hg i x)).le
      (sq_nonneg _)
  have hpoint : ∀ x, P x * positiveLog (P x / H x) ^ 2 ≤ T x := by
    intro x
    simpa only [P, H, T, mul_assoc] using
      mixture_positive_log_sq_pointwise w (fun i => g i x) (fun i => h i x)
        hw hsum (fun i => hg i x) (fun i => hh i x)
  have hleft : Integrable (fun x => P x * positiveLog (P x / H x) ^ 2) μ :=
    hTi.mono_nonneg hm (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hpoint)
  refine ⟨hleft, ?_⟩
  calc
    (∫ x, P x * positiveLog (P x / H x) ^ 2 ∂μ) ≤ ∫ x, T x ∂μ :=
      integral_mono hleft hTi hpoint
    _ = ∑ i, w i * (∫ x, g i x * positiveLog (g i x / h i x) ^ 2 ∂μ) := by
      dsimp [T]
      rw [integral_finsetSum _ (fun i _ => (hlog i).const_mul (w i))]
      simp only [integral_const_mul]

end Integration

end GMM.LogMixture

end

/-! ## Floor -/
/-!
# From square-root error to KL using a positive floor

All logarithms are used at strictly positive arguments.  In particular the
convention `Real.log 0 = 0` never supplies a missing lower-bound hypothesis.
-/

noncomputable section

open MeasureTheory

namespace GMM.Floor

/-- The quadratic logarithm bound on the good region. -/
theorem neg_two_log_le_quadratic {u : ℝ} (hu : 1 / 2 ≤ u) :
    -2 * Real.log u ≤ 2 * (1 - u) + 4 * (1 - u) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hu0
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have hpoly := mul_nonneg (sq_nonneg (u - 1)) (by linarith : 0 ≤ 2 * u - 1)
  have hbound : u⁻¹ - 1 ≤ (1 - u) + 2 * (1 - u) ^ 2 := by
    apply (mul_le_mul_iff_of_pos_left hu0).mp
    nlinarith
  linarith

theorem neg_log_one_sub_two_mul_le {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) :
    -Real.log (1 - 2 * γ) ≤ 4 * γ := by
  have ha : 0 < 1 - 2 * γ := by linarith
  have hinv : (1 - 2 * γ)⁻¹ ≤ 1 + 4 * γ := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ ha).2
    nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hγ')]
  have hlog := Real.one_sub_inv_le_log_of_pos ha
  linarith

theorem neg_log_le_of_exp_floor {s v γ : ℝ} (hγ : 0 < γ)
    (hfloor : γ * Real.exp (-v) ≤ s) :
    -Real.log s ≤ Real.log (1 / γ) + v := by
  have hlog := Real.log_le_log (mul_pos hγ (Real.exp_pos (-v))) hfloor
  rw [Real.log_mul hγ.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  simp only [one_div, Real.log_inv]
  linarith

/-- A pointwise bound that preserves the signed linear term when integrated. -/
theorem neg_log_le_good_bad {s u v γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hpoly : (1 - 2 * γ) * u ^ 2 ≤ s)
    (hfloor : γ * Real.exp (-v) ≤ s) :
    -Real.log s ≤
      4 * γ + 2 * (1 - u) + 4 * (1 - u) ^ 2 +
        (if u < 1 / 2 then Real.log (1 / γ) + v else 0) := by
  by_cases hbad : u < 1 / 2
  · simp only [hbad, ↓reduceIte]
    have hlog := neg_log_le_of_exp_floor hγ hfloor
    nlinarith [sq_nonneg (1 - u)]
  · simp only [hbad, ↓reduceIte]
    have hugood : 1 / 2 ≤ u := le_of_not_gt hbad
    have hu0 : 0 < u := by linarith
    have ha : 0 < 1 - 2 * γ := by linarith
    have hlog := Real.log_le_log (mul_pos ha (sq_pos_of_pos hu0)) hpoly
    rw [Real.log_mul ha.ne' (ne_of_gt (sq_pos_of_pos hu0)), Real.log_pow] at hlog
    have hg := neg_two_log_le_quadratic hugood
    have hγlog := neg_log_one_sub_two_mul_le hγ hγ'
    norm_num at hlog
    linarith

section Measure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Cauchy--Schwarz in the real-function form used below. -/
theorem integral_mul_le_l2 {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hid : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [hfx, hgx, mul_comm]
  rw [← hid]
  exact real_inner_le_norm _ _

variable [IsProbabilityMeasure μ]

/-- The signed linear term equals half the square-root error. -/
theorem twice_integral_one_sub_eq_energy {u : X → ℝ}
    (hu : MemLp u 2 μ) (hunit : (∫ x, u x ^ 2 ∂μ) = 1) :
    2 * (∫ x, 1 - u x ∂μ) = ∫ x, (1 - u x) ^ 2 ∂μ := by
  have hui : Integrable u μ := MemLp.integrable (by norm_num) hu
  have hc : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by simp
  have hid : (fun x => (1 - u x) ^ 2) = (fun x => 1 - 2 * u x + u x ^ 2) := by
    funext x
    ring
  have hb : Integrable (fun x => 1 - 2 * u x) μ :=
    (integrable_const 1).sub (hui.const_mul 2)
  rw [integral_sub (integrable_const 1) hui, hc, hid,
    integral_add hb hu.integrable_sq,
    integral_sub (integrable_const 1) (hui.const_mul 2), integral_const_mul, hc, hunit]
  ring

/-- Both tails of the logarithm are integrable: the positive tail is bounded
by the floor, and the negative tail by the integrable likelihood ratio. -/
theorem integrable_neg_log_of_floor {s v : X → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hs : Integrable s μ) (hv : Integrable v μ)
    (hv0 : ∀ x, 0 ≤ v x)
    (hfloor : ∀ x, γ * Real.exp (-v x) ≤ s x) :
    Integrable (fun x => -Real.log (s x)) μ := by
  have hc : 0 ≤ Real.log (1 / γ) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hγ.le hγ')
  apply ((hs.add (integrable_const (Real.log (1 / γ)))).add hv).mono'
    hs.aestronglyMeasurable.aemeasurable.log.aestronglyMeasurable.neg
  filter_upwards [] with x
  have hsp : 0 < s x := lt_of_lt_of_le (mul_pos hγ (Real.exp_pos _)) (hfloor x)
  have hlower := Real.log_le_self hsp.le
  have hupper := neg_log_le_of_exp_floor hγ (hfloor x)
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.add_apply, Pi.neg_apply]
  constructor <;> linarith [hv0 x]

/-- The floor lemma in likelihood-ratio coordinates under a probability
measure.  Here `u²` is the approximating density, `s` the smoothed density,
and `v` a nonnegative envelope for the positive log ratio of the floor.

Integrability of the KL integrand is part of the conclusion, not assumed.
Normalization of `s` is unnecessary for this inequality; its density
specialization supplies it automatically. -/
theorem floor_bound {u s v : X → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hu : MemLp u 2 μ)
    (hunit : (∫ x, u x ^ 2 ∂μ) = 1)
    (hs : Integrable s μ) (hv : MemLp v 2 μ)
    (hv0 : ∀ x, 0 ≤ v x)
    (hpoly : ∀ x, (1 - 2 * γ) * u x ^ 2 ≤ s x)
    (hfloor : ∀ x, γ * Real.exp (-v x) ≤ s x) :
    Integrable (fun x => -Real.log (s x)) μ ∧
    (∫ x, -Real.log (s x) ∂μ) ≤
      4 * γ + (5 + 4 * Real.log (1 / γ)) * (∫ x, (1 - u x) ^ 2 ∂μ) +
        2 * Real.sqrt (∫ x, (1 - u x) ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have hvi : Integrable v μ := MemLp.integrable (by norm_num) hv
  have hlog := integrable_neg_log_of_floor hγ (by linarith) hs hvi hv0 hfloor
  refine ⟨hlog, ?_⟩
  let du : X → ℝ := fun x => 1 - u x
  have hdu : MemLp du 2 μ := (memLp_const (1 : ℝ)).sub hu
  have hdui : Integrable du μ := MemLp.integrable (by norm_num) hdu
  let w : X → ℝ := {x | u x < 1 / 2}.indicator (fun _ => 1)
  have hset : NullMeasurableSet {x | u x < 1 / 2} μ :=
    nullMeasurableSet_lt hu.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hw : MemLp w 2 μ := MemLp.indicator hset (memLp_const 1)
  have hwi : Integrable w μ := MemLp.integrable (by norm_num) hw
  have hwv : Integrable (fun x => w x * v x) μ := hw.integrable_mul hv
  have hc : 0 ≤ Real.log (1 / γ) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hγ.le (by linarith))
  have hmass : (∫ x, w x ∂μ) ≤ 4 * (∫ x, du x ^ 2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hwi (hdu.integrable_sq.const_mul 4)
    filter_upwards [] with x
    by_cases hx : u x < 1 / 2
    · simp only [w, Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte]
      dsimp [du]
      nlinarith
    · simp only [w, Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hwsq : ‖hw.toLp w‖ ^ 2 = ∫ x, w x ∂μ := by
    rw [SquareRoot.norm_toLp_sq_eq_integral hw]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [w, Set.indicator]
    split_ifs <;> norm_num
  have hdu_sq := SquareRoot.norm_toLp_sq_eq_integral hdu
  have hwnorm : ‖hw.toLp w‖ ≤ 2 * ‖hdu.toLp du‖ := by
    nlinarith [norm_nonneg (hw.toLp w), norm_nonneg (hdu.toLp du)]
  have htail : (∫ x, w x * v x ∂μ) ≤ 2 * ‖hdu.toLp du‖ * ‖hv.toLp v‖ := by
    exact (integral_mul_le_l2 hw hv).trans
      (mul_le_mul_of_nonneg_right hwnorm (norm_nonneg _))
  have hpoint : ∀ x, -Real.log (s x) ≤
      4 * γ + 2 * du x + 4 * du x ^ 2 +
        Real.log (1 / γ) * w x + w x * v x := by
    intro x
    have hb := neg_log_le_good_bad hγ hγ' (hpoly x) (hfloor x)
    by_cases hx : u x < 1 / 2
    · simp only [hx, ↓reduceIte] at hb
      simp only [du, w, Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte,
        mul_one, one_mul]
      linarith
    · simp only [hx, ↓reduceIte] at hb
      simp only [du, w, Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte,
        mul_zero, zero_mul]
      linarith
  have hb0 : Integrable (fun x => 4 * γ + 2 * du x) μ :=
    (integrable_const (4 * γ)).add (hdui.const_mul 2)
  have hb1 : Integrable (fun x => 4 * γ + 2 * du x + 4 * du x ^ 2) μ :=
    hb0.add (hdu.integrable_sq.const_mul 4)
  have hb2 : Integrable (fun x => 4 * γ + 2 * du x + 4 * du x ^ 2 +
      Real.log (1 / γ) * w x) μ := hb1.add (hwi.const_mul _)
  have hbint : Integrable (fun x =>
      4 * γ + 2 * du x + 4 * du x ^ 2 +
        Real.log (1 / γ) * w x + w x * v x) μ :=
    hb2.add hwv
  have hmain := integral_mono_ae hlog hbint (Filter.Eventually.of_forall hpoint)
  rw [integral_add hb2 hwv,
    integral_add hb1 (hwi.const_mul _),
    integral_add hb0 (hdu.integrable_sq.const_mul 4),
    integral_add (integrable_const (4 * γ)) (hdui.const_mul 2)] at hmain
  simp only [integral_const_mul] at hmain
  simp only [integral_const, probReal_univ, one_smul] at hmain
  have hlinear := twice_integral_one_sub_eq_energy hu hunit
  change 2 * (∫ x, du x ∂μ) = ∫ x, du x ^ 2 ∂μ at hlinear
  have hmasslog := mul_le_mul_of_nonneg_left hmass hc
  have hrootdu : Real.sqrt (∫ x, du x ^ 2 ∂μ) = ‖hdu.toLp du‖ := by
    rw [← hdu_sq, Real.sqrt_sq (norm_nonneg _)]
  have hrootv : Real.sqrt (∫ x, v x ^ 2 ∂μ) = ‖hv.toLp v‖ := by
    rw [← SquareRoot.norm_toLp_sq_eq_integral hv, Real.sqrt_sq (norm_nonneg _)]
  change (∫ x, -Real.log (s x) ∂μ) ≤
      4 * γ + (5 + 4 * Real.log (1 / γ)) * (∫ x, du x ^ 2 ∂μ) +
        2 * Real.sqrt (∫ x, du x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ)
  rw [hrootdu, hrootv]
  nlinarith

end Measure

/-- Whitening a nonnegative density by a positive reference preserves mass. -/
theorem weighted_root_ratio_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    q * (Real.sqrt (p / q)) ^ 2 = p := by
  rw [Real.sq_sqrt (div_nonneg hp hq.le)]
  field_simp

/-- The probability-measure error is exactly the ambient Hellinger integral. -/
theorem weighted_root_ratio_error {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    q * (1 - Real.sqrt (p / q)) ^ 2 = (Real.sqrt q - Real.sqrt p) ^ 2 := by
  have hqs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hq2 := Real.sq_sqrt hq.le
  rw [Real.sqrt_div hp]
  field_simp
  nlinarith

/-- Exponentiating the negative positive-part log ratio gives a lower floor. -/
theorem exp_neg_log_pos_le_ratio {q h : ℝ} (hq : 0 < q) (hh : 0 < h) :
    Real.exp (-(max 0 (Real.log (q / h)))) ≤ h / q := by
  have hl : -(max 0 (Real.log (q / h))) ≤ Real.log (h / q) := by
    rw [Real.log_div hh.ne' hq.ne', Real.log_div hq.ne' hh.ne']
    have hm := le_max_right 0 (Real.log (q / h))
    rw [Real.log_div hq.ne' hh.ne'] at hm
    linarith
  have he := Real.exp_le_exp.mpr hl
  rwa [Real.exp_log (div_pos hh hq)] at he

theorem smooth_ratio_bounds {q p h b γ : ℝ}
    (hq : 0 < q) (hp : 0 ≤ p) (hh : 0 < h) (hb : 0 ≤ b)
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) :
    (1 - 2 * γ) * (Real.sqrt (p / q)) ^ 2 ≤
        ((1 - 2 * γ) * p + γ * h + γ * b) / q ∧
      γ * Real.exp (-(max 0 (Real.log (q / h)))) ≤
        ((1 - 2 * γ) * p + γ * h + γ * b) / q := by
  have ha : 0 ≤ 1 - 2 * γ := by linarith
  have hpr : (1 - 2 * γ) * p ≤ (1 - 2 * γ) * p + γ * h + γ * b := by
    nlinarith
  have hhr : γ * h ≤ (1 - 2 * γ) * p + γ * h + γ * b := by
    nlinarith [mul_nonneg ha hp]
  constructor
  · rw [Real.sq_sqrt (div_nonneg hp hq.le), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hpr hq.le
  · calc
      γ * Real.exp (-(max 0 (Real.log (q / h)))) ≤ γ * (h / q) :=
        mul_le_mul_of_nonneg_left (exp_neg_log_pos_le_ratio hq hh) hγ.le
      _ = (γ * h) / q := by ring
      _ ≤ ((1 - 2 * γ) * p + γ * h + γ * b) / q :=
        div_le_div_of_nonneg_right hhr hq.le

section Densities

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The positive log-ratio moment is an actual `L²` function under the target
probability measure whenever its weighted square is integrable. -/
theorem log_pos_ratio_memLp (q h : Density μ)
    (hlogmoment : Integrable
      (fun x => q x * (max 0 (Real.log (q x / h x))) ^ 2) μ) :
    MemLp (fun x => max 0 (Real.log (q x / h x))) 2 q.toMeasure := by
  have hm : AEStronglyMeasurable
      (fun x => max 0 (Real.log (q x / h x))) q.toMeasure :=
    ((aemeasurable_const.max
      (q.integrable.aestronglyMeasurable.aemeasurable.div
        h.integrable.aestronglyMeasurable.aemeasurable).log).mono_ac
          q.toMeasure_absolutelyContinuous).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  exact (q.integrable_toMeasure_iff _).2 hlogmoment

/-- The draft's Hellinger-to-KL floor lemma for genuine normalized densities.

The target `q` and the floor density `h` are strictly positive.  The polynomial
density `p` and the auxiliary density `b` may vanish.  Finite positive-log
second moment is the only extra analytic integrability hypothesis; the KL
integrand's integrability is proved in the conclusion.

The convention is `H²(q,p) = ∫ (sqrt q - sqrt p)²`, without a factor `1/2`.
-/
theorem hellinger_to_kl_floor (q p h b : Density μ) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hq : ∀ x, 0 < q x) (hh : ∀ x, 0 < h x)
    (hlogmoment : Integrable
      (fun x => q x * (max 0 (Real.log (q x / h x))) ^ 2) μ) :
    Integrable (fun x => q x * Real.log (q x / smooth γ p h b x)) μ ∧
    (∫ x, q x * Real.log (q x / smooth γ p h b x) ∂μ) ≤
      4 * γ + (5 + 4 * Real.log (1 / γ)) * Witness.hellingerSq q p +
        2 * Real.sqrt (Witness.hellingerSq q p) *
          Real.sqrt (∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ) := by
  let u : X → ℝ := fun x => Real.sqrt (p x / q x)
  let s : X → ℝ := fun x => smooth γ p h b x / q x
  let v : X → ℝ := fun x => max 0 (Real.log (q x / h x))
  have hu : MemLp u 2 q.toMeasure := Density.sqrt_ratio_memLp p q hq
  have hunit : (∫ x, u x ^ 2 ∂q.toMeasure) = 1 :=
    Density.integral_sqrt_ratio_sq p q hq
  have hs : Integrable s q.toMeasure :=
    (q.integrable_toMeasure_div_iff hq (smooth γ p h b)).2 (smooth_integrable γ p h b)
  have hv : MemLp v 2 q.toMeasure := log_pos_ratio_memLp q h hlogmoment
  have hv0 : ∀ x, 0 ≤ v x := fun _ => le_max_left _ _
  have hpr : ∀ x, (1 - 2 * γ) * u x ^ 2 ≤ s x := by
    intro x
    exact (smooth_ratio_bounds (hq x) (p.nonneg x) (hh x) (b.nonneg x) hγ hγ').1
  have hfl : ∀ x, γ * Real.exp (-v x) ≤ s x := by
    intro x
    exact (smooth_ratio_bounds (hq x) (p.nonneg x) (hh x) (b.nonneg x) hγ hγ').2
  have hcore := floor_bound hγ hγ' hu hunit hs hv hv0 hpr hfl
  have hid (x : X) : -Real.log (s x) = Real.log (q x / smooth γ p h b x) := by
    dsimp only [s]
    rw [← Real.log_inv, inv_div]
  have hki := (q.integrable_toMeasure_iff (fun x => -Real.log (s x))).1 hcore.1
  have hki' : Integrable (fun x => q x * Real.log (q x / smooth γ p h b x)) μ := by
    simpa only [hid] using hki
  have hI : (∫ x, -Real.log (s x) ∂q.toMeasure) =
      ∫ x, q x * Real.log (q x / smooth γ p h b x) ∂μ := by
    rw [q.integral_toMeasure]
    simp only [hid]
  have hE : (∫ x, (1 - u x) ^ 2 ∂q.toMeasure) = Witness.hellingerSq q p := by
    rw [Witness.hellingerSq_comm q p, Witness.hellingerSq_eq_integral_ratio p q hq]
  have hV : (∫ x, v x ^ 2 ∂q.toMeasure) = ∫ x, q x * v x ^ 2 ∂μ :=
    q.integral_toMeasure _
  refine ⟨hki', ?_⟩
  simpa only [hI, hE, hV] using hcore.2

/-- Quantitative form used for the witness: an `H² ≤ 4η²` approximation and
a positive-log second moment at most `L²` give the paper's displayed bound. -/
theorem hellinger_to_kl_floor_of_bounds (q p h b : Density μ) {γ η L : ℝ}
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hq : ∀ x, 0 < q x) (hh : ∀ x, 0 < h x)
    (hlogmoment : Integrable
      (fun x => q x * (max 0 (Real.log (q x / h x))) ^ 2) μ)
    (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hH : Witness.hellingerSq q p ≤ 4 * η ^ 2)
    (hM : (∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ) ≤ L ^ 2) :
    Integrable (fun x => q x * Real.log (q x / smooth γ p h b x)) μ ∧
    (∫ x, q x * Real.log (q x / smooth γ p h b x) ∂μ) ≤
      4 * γ + 4 * (5 + 4 * Real.log (1 / γ)) * η ^ 2 + 4 * η * L := by
  have hbase := hellinger_to_kl_floor q p h b hγ hγ' hq hh hlogmoment
  have hMn : 0 ≤ ∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (q.nonneg x) (sq_nonneg _)
  have hHs : Real.sqrt (Witness.hellingerSq q p) ≤ 2 * η := by
    nlinarith [Real.sq_sqrt (Witness.hellingerSq_nonneg q p),
      Real.sqrt_nonneg (Witness.hellingerSq q p)]
  have hMs : Real.sqrt (∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ) ≤ L := by
    nlinarith [Real.sq_sqrt hMn, Real.sqrt_nonneg
      (∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ)]
  have hprod := mul_le_mul hHs hMs (Real.sqrt_nonneg _) (by linarith : 0 ≤ 2 * η)
  have hc : 0 ≤ 5 + 4 * Real.log (1 / γ) := by
    have hl : 0 ≤ Real.log (1 / γ) := by
      rw [one_div, Real.log_inv]
      exact neg_nonneg.mpr (Real.log_nonpos hγ.le (by linarith))
    linarith
  have hterm := mul_le_mul_of_nonneg_left hH hc
  refine ⟨hbase.1, ?_⟩
  nlinarith [hbase.2]

end Densities

end GMM.Floor

end

/-! ## Budget -/
/-!
# The explicit approximation and smoothing error budget

This file verifies the constants in the draft, including its logarithmic term.
The estimates are deliberately elementary: `log t ≤ t` already suffices.
-/

noncomputable section

open MeasureTheory

namespace GMM.Budget

def gamma (ε : ℝ) : ℝ := ε ^ 2 / 64

def rootTolerance (ε L : ℝ) : ℝ := ε ^ 2 / (256 * L)

/-- A convenient stronger budget that covers the paper's parameter choices. -/
theorem floor_budget {γ η L : ℝ}
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hη : 0 ≤ η) (hL : 1 ≤ L) (hηL : 4 * η * L ≤ γ) :
    4 * γ + 4 * (5 + 4 * Real.log (1 / γ)) * η ^ 2 + 4 * η * L ≤ 8 * γ := by
  have hηb : 4 * η ≤ γ := by
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hL)]
  have hηsq : 16 * η ^ 2 ≤ γ ^ 2 := by
    have hm := mul_le_mul hηb hηb (by linarith : 0 ≤ 4 * η) hγ.le
    nlinarith
  have hlog0 : 0 ≤ Real.log (1 / γ) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hγ.le (by linarith))
  have hlogγ : γ * Real.log (1 / γ) ≤ 1 := by
    calc
      γ * Real.log (1 / γ) ≤ γ * (1 / γ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) hγ.le
      _ = 1 := by field_simp
  have hlogγsq : γ ^ 2 * Real.log (1 / γ) ≤ γ := by
    have hm := mul_le_mul_of_nonneg_left hlogγ hγ.le
    nlinarith
  have hγsq : γ ^ 2 ≤ γ / 4 := by
    have hm := mul_le_mul_of_nonneg_left hγ' hγ.le
    nlinarith
  have hterm := mul_le_mul_of_nonneg_left hηsq
    (by linarith : 0 ≤ 5 + 4 * Real.log (1 / γ))
  nlinarith

theorem gamma_pos {ε : ℝ} (hε : 0 < ε) : 0 < gamma ε := by
  unfold gamma
  positivity

theorem gamma_le_quarter {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    gamma ε ≤ 1 / 4 := by
  unfold gamma
  nlinarith

theorem rootTolerance_nonneg {ε L : ℝ} (hL : 1 ≤ L) :
    0 ≤ rootTolerance ε L := by
  unfold rootTolerance
  positivity

theorem rootTolerance_lt_one {ε L : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) :
    rootTolerance ε L < 1 := by
  unfold rootTolerance
  apply (div_lt_iff₀ (by linarith : 0 < 256 * L)).2
  nlinarith

theorem four_rootTolerance_mul {ε L : ℝ} (hL : 1 ≤ L) :
    4 * rootTolerance ε L * L = gamma ε := by
  have hL0 : L ≠ 0 := by linarith
  unfold rootTolerance gamma
  field_simp; ring

/-- The exact paper choices satisfy the advertised `ε²/8` witness KL budget. -/
theorem paper_budget {ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) :
    4 * gamma ε + 4 * (5 + 4 * Real.log (1 / gamma ε)) *
        (rootTolerance ε L) ^ 2 + 4 * rootTolerance ε L * L ≤ ε ^ 2 / 8 := by
  have hbound := floor_budget (gamma_pos hε) (gamma_le_quarter hε.le hε1)
    (rootTolerance_nonneg hL) hL (le_of_eq (four_rootTolerance_mul hL))
  calc
    _ ≤ 8 * gamma ε := hbound
    _ = ε ^ 2 / 8 := by unfold gamma; ring

section Densities

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A concrete small-KL witness, using actual densities and the fixed paper
parameters.  The hypotheses are precisely the Hellinger approximation and
positive-log moment bounds supplied by preceding stages. -/
theorem paper_witness_kl (q p h b : Density μ) {ε L : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (hq : ∀ x, 0 < q x) (hh : ∀ x, 0 < h x)
    (hlogmoment : Integrable
      (fun x => q x * (max 0 (Real.log (q x / h x))) ^ 2) μ)
    (hH : Witness.hellingerSq q p ≤ 4 * (rootTolerance ε L) ^ 2)
    (hM : (∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ) ≤ L ^ 2) :
    Integrable (fun x => q x * Real.log (q x / smooth (gamma ε) p h b x)) μ ∧
      (∫ x, q x * Real.log (q x / smooth (gamma ε) p h b x) ∂μ) ≤ ε ^ 2 / 8 := by
  have hfloor := Floor.hellinger_to_kl_floor_of_bounds q p h b
    (gamma_pos hε) (gamma_le_quarter hε.le hε1) hq hh hlogmoment
    (rootTolerance_nonneg hL) (by linarith : 0 ≤ L) hH hM
  exact ⟨hfloor.1, hfloor.2.trans (paper_budget hε hε1 hL)⟩

end Densities

end GMM.Budget

end

/-! ## Distances -/
/-!
# Density distances and the final conversion to total variation

`tv` uses the paper's convention `TV(p,q) = (1/2) ∫ |p-q|`.
`hellingerSq` is the unhalved square-root integral from `GMM.Witness`.

The proved chain is `TV² ≤ H² ≤ KL`, and hence `TV ≤ sqrt(KL)`.
This suffices for the paper's error budget. It does not claim the sharper
Pinsker factor `TV² ≤ KL/2`. Every theorem involving the real-valued KL
integral explicitly requires its integrability and positivity of the
denominator density.
-/

noncomputable section

open MeasureTheory

namespace GMM.Distances

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Total variation in the normalized density convention. -/
def tv (p q : Density μ) : ℝ := (∫ x, |p x - q x| ∂μ) / 2

/-- The real KL integral. The theorems below require integrability explicitly. -/
def kl (p q : Density μ) : ℝ := ∫ x, p x * Real.log (p x / q x) ∂μ

theorem tv_integrable (p q : Density μ) : Integrable (fun x => |p x - q x|) μ :=
  (p.integrable.sub q.integrable).abs

theorem tv_nonneg (p q : Density μ) : 0 ≤ tv p q :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem tv_comm (p q : Density μ) : tv p q = tv q p := by
  simp only [tv, abs_sub_comm]

/-- Real-function Cauchy--Schwarz, using the actual `L²` inner product. -/
theorem integral_mul_le_l2 {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hid : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [hfx, hgx, mul_comm]
  rw [← hid]
  exact real_inner_le_norm _ _

/-- The actual total variation/square-root-distance inequality for densities. -/
theorem tv_sq_le_hellingerSq (p q : Density μ) :
    (tv p q) ^ 2 ≤ Witness.hellingerSq p q := by
  let f : X → ℝ := fun x => Real.sqrt (p x) - Real.sqrt (q x)
  let g : X → ℝ := fun x => Real.sqrt (p x) + Real.sqrt (q x)
  have hf : MemLp f 2 μ := (Witness.sqrtDensity_memLp p).sub (Witness.sqrtDensity_memLp q)
  have hg : MemLp g 2 μ := (Witness.sqrtDensity_memLp p).add (Witness.sqrtDensity_memLp q)
  have hfa : MemLp (fun x => |f x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hga : MemLp (fun x => |g x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using hg.norm
  have hfactor : (∫ x, |p x - q x| ∂μ) = ∫ x, |f x| * |g x| ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    have heq : p x - q x = f x * g x := by
      dsimp [f, g]
      nlinarith [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)]
    rw [heq, abs_mul]
  have hcs : (∫ x, |p x - q x| ∂μ) ≤
      ‖hfa.toLp (fun x => |f x|)‖ * ‖hga.toLp (fun x => |g x|)‖ := by
    rw [hfactor]
    exact integral_mul_le_l2 hfa hga
  have hnormf : ‖hfa.toLp (fun x => |f x|)‖ ^ 2 = Witness.hellingerSq p q := by
    rw [SquareRoot.norm_toLp_sq_eq_integral hfa]
    simp only [sq_abs, f, Witness.hellingerSq]
  have hnormg : ‖hga.toLp (fun x => |g x|)‖ ^ 2 ≤ 4 := by
    rw [SquareRoot.norm_toLp_sq_eq_integral hga]
    simp only [sq_abs]
    calc
      (∫ x, g x ^ 2 ∂μ) ≤ ∫ x, 2 * p x + 2 * q x ∂μ := by
        apply integral_mono hg.integrable_sq
          ((p.integrable.const_mul 2).add (q.integrable.const_mul 2))
        intro x
        dsimp [g]
        nlinarith [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x),
          sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x))]
      _ = 4 := by
        rw [integral_add (p.integrable.const_mul 2) (q.integrable.const_mul 2)]
        simp only [integral_const_mul, p.mass_one, q.mass_one]
        norm_num
  have hnormg' : ‖hga.toLp (fun x => |g x|)‖ ≤ 2 := by
    nlinarith [norm_nonneg (hga.toLp (fun x => |g x|))]
  have hcs' := hcs.trans
    (mul_le_mul_of_nonneg_left hnormg' (norm_nonneg (hfa.toLp (fun x => |f x|))))
  have htv : tv p q ≤ ‖hfa.toLp (fun x => |f x|)‖ := by
    unfold tv
    linarith
  exact (pow_le_pow_left₀ (tv_nonneg p q) htv 2).trans_eq hnormf

theorem tv_le_sqrt_hellingerSq (p q : Density μ) :
    tv p q ≤ Real.sqrt (Witness.hellingerSq p q) :=
  Real.le_sqrt_of_sq_le (tv_sq_le_hellingerSq p q)

/-- The scalar logarithm inequality, with the mass correction kept pointwise.
The case where the numerator vanishes is handled explicitly. -/
theorem sqrt_sub_sq_le_kl_correction {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a * Real.log (a / b) - a + b := by
  by_cases ha0 : a = 0
  · simp only [ha0, Real.sqrt_zero, zero_sub, neg_sq, zero_mul, sub_zero, zero_add]
    exact (Real.sq_sqrt hb.le).le
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha'
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
    have hlog := Real.log_le_sub_one_of_pos (div_pos hsb hsa)
    have heq : Real.log (a / b) = -2 * Real.log (Real.sqrt b / Real.sqrt a) := by
      rw [Real.log_div ha'.ne' hb.ne', Real.log_div hsb.ne' hsa.ne',
        Real.log_sqrt hb.le, Real.log_sqrt ha]
      ring
    have hcross : a * (Real.sqrt b / Real.sqrt a) = Real.sqrt a * Real.sqrt b := by
      calc
        _ = (Real.sqrt a) ^ 2 * (Real.sqrt b / Real.sqrt a) := by
          rw [Real.sq_sqrt ha]
        _ = Real.sqrt a * Real.sqrt b := by
          field_simp
    have hscaled := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * a)
    rw [heq]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]

/-- Hellinger squared is bounded by the actual KL integral.
Integrability prevents the totalized Bochner integral from hiding divergence. -/
theorem hellingerSq_le_kl (p q : Density μ) (hq : ∀ x, 0 < q x)
    (hkl : Integrable (fun x => p x * Real.log (p x / q x)) μ) :
    Witness.hellingerSq p q ≤ kl p q := by
  calc
    Witness.hellingerSq p q ≤
        ∫ x, p x * Real.log (p x / q x) - p x + q x ∂μ := by
      apply integral_mono (Witness.hellinger_integrable p q)
        ((hkl.sub p.integrable).add q.integrable)
      intro x
      exact sqrt_sub_sq_le_kl_correction (p.nonneg x) (hq x)
    _ = kl p q := by
      have hi : Integrable (fun x => p x * Real.log (p x / q x) - p x) μ :=
        hkl.sub p.integrable
      rw [integral_add hi q.integrable,
        integral_sub hkl p.integrable, p.mass_one, q.mass_one]
      unfold kl
      ring

theorem kl_nonneg (p q : Density μ) (hq : ∀ x, 0 < q x)
    (hkl : Integrable (fun x => p x * Real.log (p x / q x)) μ) :
    0 ≤ kl p q :=
  (Witness.hellingerSq_nonneg p q).trans (hellingerSq_le_kl p q hq hkl)

theorem tv_sq_le_kl (p q : Density μ) (hq : ∀ x, 0 < q x)
    (hkl : Integrable (fun x => p x * Real.log (p x / q x)) μ) :
    (tv p q) ^ 2 ≤ kl p q :=
  (tv_sq_le_hellingerSq p q).trans (hellingerSq_le_kl p q hq hkl)

theorem tv_le_sqrt_kl (p q : Density μ) (hq : ∀ x, 0 < q x)
    (hkl : Integrable (fun x => p x * Real.log (p x / q x)) μ) :
    tv p q ≤ Real.sqrt (kl p q) :=
  Real.le_sqrt_of_sq_le (tv_sq_le_kl p q hq hkl)

theorem tv_le_of_kl_le_sq (p q : Density μ) (hq : ∀ x, 0 < q x)
    (hkl : Integrable (fun x => p x * Real.log (p x / q x)) μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hbound : kl p q ≤ ε ^ 2) : tv p q ≤ ε := by
  have hs := (tv_sq_le_kl p q hq hkl).trans hbound
  nlinarith [tv_nonneg p q]

end GMM.Distances

end

/-! ## Assembly -/
/-!
# The deterministic GMM learning reduction

The witness theorem consumes component polynomial-approximation certificates
and component positive-log moment bounds.  It constructs the actual grouped
PSD matrices and proves the KL bound for their actual normalized density.

The statistical theorem below is conditional on a uniform-loss event and an
empirical optimization tolerance.  It does not assert a probability or runtime
for producing these inputs.
-/

noncomputable section

open MeasureTheory

namespace GMM.Assembly

variable {X I J N : Type*} [MeasurableSpace X]
  [Fintype J] [Fintype N] [DecidableEq N] {μ : Measure X}

section References

variable [Fintype I] [DecidableEq J]

/-- The trace-weighted floor of the grouped witness is the same-weight
mixture of the matched references. -/
theorem referenceDensity_witness_formula (R : OrthonormalReferences μ J N)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (matchRef : I → J) (c : I → N → ℝ) (hc : ∀ i, c i ≠ 0) (x : X) :
    R.referenceDensity (Witness.feasible w hw hsum matchRef c hc) x =
      ∑ i, w i * R.reference (matchRef i) x := by
  change (∑ j, (Witness.blocks w matchRef c j).trace * R.reference j x) = _
  simp only [Witness.trace_blocks w matchRef c hc, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end References

variable [Nonempty J] [Nonempty N]

/-- The model at the exact smoothing parameter prescribed by the draft. -/
def paperModel (R : OrthonormalReferences μ J N) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (A : Feasible J N) : Density μ :=
  R.fittedDensity A (Budget.gamma ε) (Budget.gamma_pos hε).le
    ((Budget.gamma_le_quarter hε.le hε1).trans (by norm_num))

theorem paperModel_pos (R : OrthonormalReferences μ J N) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (A : Feasible J N)
    (href : ∀ j x, 0 < R.reference j x) (x : X) :
    0 < paperModel R ε hε hε1 A x := by
  exact R.fittedDensity_pos A (Budget.gamma ε) (Budget.gamma_pos hε)
    ((Budget.gamma_le_quarter hε.le hε1).trans (by norm_num)) href x

/-- The actual PSD witness, obtained from the paper's original weighted
square-root-ratio approximation and component log-moment hypotheses. -/
theorem exists_psd_kl_witness [Fintype I] [DecidableEq J]
    (R : OrthonormalReferences μ J N)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (g : I → Density μ) (hg : ∀ i x, 0 < g i x)
    (matchRef : I → J) (c : I → N → ℝ)
    (href : ∀ j x, 0 < R.reference j x)
    {ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (happrox : ∀ i, (∫ x, R.reference (matchRef i) x *
      (Witness.expansion (c i) (R.feature (matchRef i) x) -
        Real.sqrt (g i x / R.reference (matchRef i) x)) ^ 2 ∂μ)
          ≤ (Budget.rootTolerance ε L) ^ 2)
    (hlog : ∀ i, Integrable (fun x => g i x *
      LogMixture.positiveLog (g i x / R.reference (matchRef i) x) ^ 2) μ)
    (hmoment : ∀ i, (∫ x, g i x *
      LogMixture.positiveLog (g i x / R.reference (matchRef i) x) ^ 2 ∂μ) ≤ L ^ 2) :
    ∃ A : Feasible J N,
      (∀ j, A.block j = Witness.blocks w matchRef c j) ∧
      Integrable (fun x => Witness.mixture w hw hsum g x *
        Real.log (Witness.mixture w hw hsum g x / paperModel R ε hε hε1 A x)) μ ∧
      Distances.kl (Witness.mixture w hw hsum g) (paperModel R ε hε hε1 A) ≤ ε ^ 2 / 8 := by
  let η := Budget.rootTolerance ε L
  have hη0 : 0 ≤ η := Budget.rootTolerance_nonneg hL
  have hη1 : η < 1 := Budget.rootTolerance_lt_one hε.le hε1 hL
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    apply Witness.coefficients_ne_zero_of_approximation R (matchRef i) (c i) (g i) hη0 hη1
    rw [Witness.integral_ratio_error_eq R (matchRef i) (c i) (g i) (href (matchRef i))]
    exact happrox i
  let A : Feasible J N := Witness.feasible w hw hsum matchRef c hc
  let q : Density μ := Witness.mixture w hw hsum g
  let hm : I → Density μ := fun i => R.reference (matchRef i)
  have hrefA (x : X) : R.referenceDensity A x = ∑ i, w i * hm i x :=
    referenceDensity_witness_formula R w hw hsum matchRef c hc x
  have hqpos : ∀ x, 0 < q x := fun x =>
    LogMixture.weighted_positive_sum w (fun i => g i x) hw hsum (fun i => hg i x)
  have hhpos : ∀ x, 0 < R.referenceDensity A x := by
    intro x
    rw [hrefA]
    exact LogMixture.weighted_positive_sum w (fun i => hm i x) hw hsum
      (fun i => href (matchRef i) x)
  have hH : Witness.hellingerSq q (R.rawDensity A) ≤ 4 * η ^ 2 := by
    have hb := Witness.hellingerSq_rawDensity_witness_le R w hw hsum matchRef c hc
      g (fun _ => η) (fun _ => hη0) (fun _ => hη1)
      (fun i x => href (matchRef i) x) happrox
    have hs : (∑ i, w i * (2 * η ^ 2)) = 2 * η ^ 2 := by
      rw [← Finset.sum_mul, hsum, one_mul]
    rw [hs] at hb
    exact hb.trans (by nlinarith [sq_nonneg η])
  have hmix := LogMixture.mixture_positive_log_sq_integral w hw hsum g hm hg
    (fun i x => href (matchRef i) x) hlog
  have hfun :
      (fun x => q x * (max 0 (Real.log (q x / R.referenceDensity A x))) ^ 2) =
      (fun x => (∑ i, w i * g i x) * LogMixture.positiveLog
        ((∑ i, w i * g i x) / (∑ i, w i * hm i x)) ^ 2) := by
    funext x
    rw [hrefA]
    rfl
  have hlogA : Integrable
      (fun x => q x * (max 0 (Real.log (q x / R.referenceDensity A x))) ^ 2) μ := by
    rw [hfun]
    exact hmix.1
  have hMA : (∫ x, q x * (max 0 (Real.log (q x / R.referenceDensity A x))) ^ 2 ∂μ)
      ≤ L ^ 2 := by
    rw [hfun]
    calc
      _ ≤ ∑ i, w i * (∫ x, g i x *
          LogMixture.positiveLog (g i x / hm i x) ^ 2 ∂μ) := hmix.2
      _ ≤ ∑ i, w i * L ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmoment i) (hw i)
      _ = L ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hb := Budget.paper_witness_kl q (R.rawDensity A) (R.referenceDensity A)
    R.envelopeDensity hε hε1 hL hqpos hhpos hlogA hH hMA
  exact ⟨A, fun _ => rfl, hb.1, hb.2⟩

/-- The actual population objective used for empirical relative-log-loss fitting. -/
def populationRisk (q r b : Density μ) : ℝ :=
  ∫ x, q x * relativeLoss r b x ∂μ

/-- The common envelope makes every model's weighted relative loss integrable.
No target entropy or absolute density bound is needed. -/
theorem paperRisk_integrable (R : OrthonormalReferences μ J N) (q : Density μ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (A : Feasible J N)
    (href : ∀ j x, 0 < R.reference j x) :
    Integrable (fun x => q x *
      relativeLoss (paperModel R ε hε hε1 A) R.envelopeDensity x) μ := by
  let M : ℝ := (Fintype.card J : ℝ) * (Fintype.card N : ℝ)
  let C : ℝ := |Real.log M| + |Real.log (1 / Budget.gamma ε)|
  have hm : AEStronglyMeasurable (fun x => q x *
      relativeLoss (paperModel R ε hε hε1 A) R.envelopeDensity x) μ := by
    exact (q.integrable.aestronglyMeasurable.aemeasurable.mul
      (((paperModel R ε hε hε1 A).integrable.aestronglyMeasurable.aemeasurable.div
        R.envelopeDensity.integrable.aestronglyMeasurable.aemeasurable).log.neg)).aestronglyMeasurable
  have hb (x : X) :
      |relativeLoss (paperModel R ε hε hε1 A) R.envelopeDensity x| ≤ C := by
    have hi := R.fitted_relativeLoss_bounds A (Budget.gamma ε) (Budget.gamma_pos hε)
      ((Budget.gamma_le_quarter hε.le hε1).trans (by norm_num)) href x
    change -Real.log M ≤ relativeLoss (paperModel R ε hε hε1 A) R.envelopeDensity x ∧
      relativeLoss (paperModel R ε hε hε1 A) R.envelopeDensity x ≤
        Real.log (1 / Budget.gamma ε) at hi
    apply abs_le.mpr
    dsimp only [C]
    constructor <;> linarith [hi.1, hi.2, le_abs_self (Real.log M),
      le_abs_self (Real.log (1 / Budget.gamma ε)), abs_nonneg (Real.log M),
      abs_nonneg (Real.log (1 / Budget.gamma ε))]
  apply (q.integrable.mul_const C).mono' hm
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hb x) (q.nonneg x)

/-- Actual KL and total-variation guarantee on the stated uniform-loss event.

The reference-normalized population risk and KL shift are derived as integral
identities.  Integrability of the shift is obtained from the KL witness and
its bounded loss; it is not an independent entropy assumption.  Statistical
concentration and the production of an empirical optimizer remain separate
inputs to this deterministic theorem. -/
theorem learned_density_tv_on_event (R : OrthonormalReferences μ J N) (q : Density μ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (href : ∀ j x, 0 < R.reference j x) (hq : ∀ x, 0 < q x)
    (Astar Ahat : Feasible J N) (empirical : Feasible J N → ℝ)
    (hwitness_int : Integrable (fun x => q x *
      Real.log (q x / paperModel R ε hε hε1 Astar x)) μ)
    (hwitness : Distances.kl q (paperModel R ε hε hε1 Astar) ≤ ε ^ 2 / 8)
    (hdev : ∀ A, |empirical A -
      populationRisk q (paperModel R ε hε hε1 A) R.envelopeDensity| ≤ ε ^ 2 / 16)
    (hopt : empirical Ahat ≤ empirical Astar + ε ^ 2 / 16) :
    Integrable (fun x => q x * Real.log (q x / paperModel R ε hε hε1 Ahat x)) μ ∧
      Distances.kl q (paperModel R ε hε hε1 Ahat) ≤ 5 * ε ^ 2 / 16 ∧
      Distances.tv q (paperModel R ε hε hε1 Ahat) ≤ ε := by
  let b := R.envelopeDensity
  let model : Feasible J N → Density μ := paperModel R ε hε hε1
  have hmodel (A : Feasible J N) (x : X) : 0 < model A x :=
    paperModel_pos R ε hε hε1 A href x
  have hbpos : ∀ x, 0 < b x := R.envelopeDensity_pos href
  have hloss (A : Feasible J N) :
      Integrable (fun x => q x * relativeLoss (model A) b x) μ :=
    paperRisk_integrable R q ε hε hε1 A href
  have hbasefun : (fun x => q x * Real.log (q x / b x)) =
      (fun x => q x * Real.log (q x / model Astar x) -
        q x * relativeLoss (model Astar) b x) := by
    funext x
    rw [log_ratio_decompose (hq x) (hmodel Astar x) (hbpos x)]
    unfold relativeLoss
    ring
  have hbase : Integrable (fun x => q x * Real.log (q x / b x)) μ := by
    rw [hbasefun]
    exact hwitness_int.sub (hloss Astar)
  let C := ∫ x, q x * Real.log (q x / b x) ∂μ
  have hidentity (A : Feasible J N) :=
    kl_integral_eq_relativeRisk_add q (model A) b hq (hmodel A) hbpos hbase (hloss A)
  have hshift (A : Feasible J N) :
      Distances.kl q (model A) = populationRisk q (model A) b + C :=
    (hidentity A).2
  have hkl : Distances.kl q (model Ahat) ≤ 5 * ε ^ 2 / 16 :=
    paper_kl_budget (fun A => Distances.kl q (model A))
      (fun A => populationRisk q (model A) b) empirical Set.univ Astar Ahat C ε
      (Set.mem_univ _) (Set.mem_univ _)
      (fun A _ => hshift A) (fun A _ => hdev A) hopt hwitness
  have htv : Distances.tv q (model Ahat) ≤ ε := by
    apply Distances.tv_le_of_kl_le_sq q (model Ahat) (hmodel Ahat) (hidentity Ahat).1 hε.le
    exact hkl.trans (by nlinarith [sq_nonneg ε])
  exact ⟨(hidentity Ahat).1, hkl, htv⟩

end GMM.Assembly

end

/-! ## HermiteGaussian -/
noncomputable section

open MeasureTheory ProbabilityTheory Polynomial

namespace GMM.HermiteGaussian

def standardGaussian : Measure ℝ := gaussianReal 0 1

def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem polynomial_integrable (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) standardGaussian := by
  have hp (n : ℕ) : Integrable (fun x : ℝ => x ^ n) standardGaussian := by
    simpa [standardGaussian] using
      (integrable_pow_of_mem_interior_integrableExpSet
        (X := id) (μ := gaussianReal 0 1) (by simp) n)
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun n _ => (hp n).const_mul (p.coeff n)

theorem weighted_polynomial_integrable (p : Polynomial ℝ) :
    Integrable (fun x => phi x * p.eval x) (volume : Measure ℝ) := by
  have hp := polynomial_integrable p
  have hw : Integrable (fun x => p.eval x)
      ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    simpa [standardGaussian, gaussianReal, one_ne_zero] using hp
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp hw
  simpa only [toReal_gaussianPDF, smul_eq_mul, phi] using h

def expectation (p : Polynomial ℝ) : ℝ := ∫ x, p.eval x ∂standardGaussian

theorem expectation_eq_weighted (p : Polynomial ℝ) :
    expectation p = ∫ x, phi x * p.eval x := by
  exact integral_gaussianReal_eq_integral_smul (by simp : (1 : NNReal) ≠ 0)

theorem expectation_add (p q : Polynomial ℝ) :
    expectation (p + q) = expectation p + expectation q := by
  simp only [expectation, Polynomial.eval_add]
  exact integral_add (polynomial_integrable p) (polynomial_integrable q)

theorem expectation_sub (p q : Polynomial ℝ) :
    expectation (p - q) = expectation p - expectation q := by
  simp only [expectation, Polynomial.eval_sub]
  exact integral_sub (polynomial_integrable p) (polynomial_integrable q)

theorem expectation_C_mul (c : ℝ) (p : Polynomial ℝ) :
    expectation (C c * p) = c * expectation p := by
  simp only [expectation, Polynomial.eval_mul, Polynomial.eval_C, integral_const_mul]

@[simp] theorem expectation_zero : expectation 0 = 0 := by simp [expectation]

@[simp] theorem expectation_one : expectation 1 = 1 := by
  simp [expectation, standardGaussian]

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have he : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    norm_num
    ring
  have hphi : phi = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
    funext y
    simp [phi, gaussianPDFReal]
  rw [hphi]
  convert he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

/-- Stein's identity for every real polynomial under an actual standard
Gaussian measure. All integrability is derived from Gaussian moments. -/
theorem stein_polynomial (p : Polynomial ℝ) :
    expectation (X * p) = expectation p.derivative := by
  have hi : Integrable (fun x => p.eval x * (-x * phi x)) := by
    convert (weighted_polynomial_integrable (X * p)).neg using 1
    funext x
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Pi.neg_apply]
    ring
  have hd : Integrable (fun x => p.derivative.eval x * phi x) := by
    simpa only [mul_comm] using weighted_polynomial_integrable p.derivative
  have hprod : Integrable (fun x => p.eval x * phi x) := by
    simpa only [mul_comm] using weighted_polynomial_integrable p
  have hb := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => p.eval x) (v := phi)
    (u' := fun x => p.derivative.eval x) (v' := fun x => -x * phi x)
    (fun x _ => p.hasDerivAt x) (fun x _ => hasDerivAt_phi x) hi hd hprod
  have hx : (fun x => p.eval x * (-x * phi x)) =
      (fun x => -(phi x * (X * p).eval x)) := by
    funext x
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  rw [hx, integral_neg] at hb
  rw [expectation_eq_weighted, expectation_eq_weighted]
  have hd' : (∫ x, p.derivative.eval x * phi x) = ∫ x, phi x * p.derivative.eval x := by
    congr 1
    funext x
    ring
  rw [hd'] at hb
  linarith

/-- Real probabilists' Hermite polynomials, in the same recurrence as mathlib. -/
def he : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => X * he n - (he n).derivative

@[simp] theorem he_zero : he 0 = 1 := rfl

theorem he_succ (n : ℕ) : he (n + 1) = X * he n - (he n).derivative := rfl

theorem he_eq_map_hermite (n : ℕ) :
    he n = (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  induction n with
  | zero => simp [he, Polynomial.hermite_zero]
  | succ n ih => simp [he_succ, Polynomial.hermite_succ, ih, Polynomial.derivative_map]

theorem derivative_he_succ (n : ℕ) :
    (he (n + 1)).derivative = C (n + 1 : ℝ) * he n := by
  induction n with
  | zero => simp [he, Polynomial.derivative_X]
  | succ n ih =>
    rw [he_succ (n + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add]
    rw [he_succ n]
    push_cast
    simp only [map_add, map_one]
    ring

/-- Creation/annihilation adjoint identity for the Hermite recurrence. -/
theorem expectation_he_succ_mul (n : ℕ) (p : Polynomial ℝ) :
    expectation (he (n + 1) * p) = expectation (he n * p.derivative) := by
  rw [he_succ]
  have hid : (X * he n - (he n).derivative) * p =
      X * (he n * p) - (he n).derivative * p := by ring
  rw [hid, expectation_sub, stein_polynomial, Polynomial.derivative_mul,
    expectation_add]
  ring

@[simp] theorem expectation_he_succ (n : ℕ) : expectation (he (n + 1)) = 0 := by
  simpa using expectation_he_succ_mul n 1

/-- Full orthogonality and exact factorial normalization under N(0,1). -/
theorem hermite_orthogonality (n m : ℕ) :
    expectation (he n * he m) = if n = m then (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [expectation_he_succ_mul, derivative_he_succ]
      have hid : he n * (C (m + 1 : ℝ) * he m) =
          C (m + 1 : ℝ) * (he n * he m) := by ring
      rw [hid, expectation_C_mul, ih]
      by_cases h : n = m
      · subst m
        simp [Nat.factorial_succ]
      · simp [h]

/-- The normalized probabilists' Hermite polynomial. -/
def normalizedHe (n : ℕ) : Polynomial ℝ :=
  C (Real.sqrt (n.factorial : ℝ))⁻¹ * he n

theorem factorial_sqrt_pos (n : ℕ) : 0 < Real.sqrt (n.factorial : ℝ) := by
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))

@[simp] theorem normalizedHe_zero : normalizedHe 0 = 1 := by
  simp [normalizedHe]

/-- Exact orthonormality, with normalization derived from the factorial
moment rather than postulated as a feature-system field. -/
theorem normalized_hermite_orthonormality (n m : ℕ) :
    expectation (normalizedHe n * normalizedHe m) = if n = m then 1 else 0 := by
  have hid : normalizedHe n * normalizedHe m =
      C ((Real.sqrt (n.factorial : ℝ))⁻¹ * (Real.sqrt (m.factorial : ℝ))⁻¹) *
        (he n * he m) := by
    simp only [normalizedHe, map_mul]
    ring
  rw [hid, expectation_C_mul, hermite_orthogonality]
  by_cases h : n = m
  · subst m
    simp only [ite_true]
    have hs := Real.sq_sqrt (show 0 ≤ (n.factorial : ℝ) by positivity)
    have hn := ne_of_gt (factorial_sqrt_pos n)
    field_simp
    nlinarith
  · simp [h]

/-- The standard normal as a certified density with respect to Lebesgue measure. -/
def standardDensity : Density (volume : Measure ℝ) where
  toFun := phi
  nonneg := gaussianPDFReal_nonneg 0 1
  integrable := integrable_gaussianPDFReal 0 1
  mass_one := integral_gaussianPDFReal_eq_one 0 (by simp)

theorem standardDensity_pos (x : ℝ) : 0 < standardDensity x := by
  exact gaussianPDFReal_pos 0 1 x (by simp)

theorem normalized_products_integrable (n m : ℕ) :
    Integrable (fun x => phi x * (normalizedHe n).eval x * (normalizedHe m).eval x) := by
  simpa only [Polynomial.eval_mul, mul_assoc] using
    weighted_polynomial_integrable (normalizedHe n * normalizedHe m)

theorem normalized_products_integral (n m : ℕ) :
    (∫ x, phi x * (normalizedHe n).eval x * (normalizedHe m).eval x) =
      if n = m then 1 else 0 := by
  have h := normalized_hermite_orthonormality n m
  rw [expectation_eq_weighted] at h
  simpa only [Polynomial.eval_mul, mul_assoc] using h

/-- An actual, finite Hermite feature system over the standard Gaussian.
This discharges every field of `OrthonormalReferences`. -/
def standardReferences (J : Type*) [Fintype J] (D : ℕ) :
    OrthonormalReferences (volume : Measure ℝ) J (Fin (D + 1)) where
  reference := fun _ => standardDensity
  feature := fun _ x n => (normalizedHe n.val).eval x
  products_integrable := fun _ n m => normalized_products_integrable n.val m.val
  orthonormal := by
    intro j n m
    simpa only [Fin.ext_iff, standardDensity] using normalized_products_integral n.val m.val
  constantIndex := 0
  constantFeature := by intro j x; simp

end GMM.HermiteGaussian

end

/-! ## TensorHermite -/
noncomputable section

open MeasureTheory Polynomial
open scoped BigOperators

namespace GMM.TensorHermite

variable {ι : Type*} [Fintype ι]

/-- The Lebesgue density of independent standard Gaussian coordinates. -/
def standardDensity : Density (volume : Measure (ι → ℝ)) where
  toFun x := ∏ i, HermiteGaussian.phi (x i)
  nonneg x := Finset.prod_nonneg fun i _ => HermiteGaussian.standardDensity.nonneg (x i)
  integrable := Integrable.fintype_prod fun _ => HermiteGaussian.standardDensity.integrable
  mass_one := by
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [show (∫ x, HermiteGaussian.phi x) = 1 from HermiteGaussian.standardDensity.mass_one,
      Finset.prod_const_one]

theorem standardDensity_pos (x : ι → ℝ) : 0 < standardDensity x := by
  exact Finset.prod_pos fun i _ => HermiteGaussian.standardDensity_pos (x i)

/-- The tensor product normalized Hermite polynomial, indexed by its
coordinate degrees. -/
def tensor (a : ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∏ i, (HermiteGaussian.normalizedHe (a i)).eval (x i)

@[simp] theorem tensor_zero (x : ι → ℝ) : tensor (fun _ => 0) x = 1 := by
  simp [tensor]

theorem weighted_product_formula (a b : ι → ℕ) (x : ι → ℝ) :
    standardDensity x * tensor a x * tensor b x =
      ∏ i, HermiteGaussian.phi (x i) *
        (HermiteGaussian.normalizedHe (a i)).eval (x i) *
        (HermiteGaussian.normalizedHe (b i)).eval (x i) := by
  simp only [standardDensity, tensor, Finset.prod_mul_distrib]

theorem tensor_products_integrable (a b : ι → ℕ) :
    Integrable (fun x => standardDensity x * tensor a x * tensor b x)
      (volume : Measure (ι → ℝ)) := by
  simp_rw [weighted_product_formula]
  exact Integrable.fintype_prod fun i =>
    HermiteGaussian.normalized_products_integrable (a i) (b i)

/-- Multivariate orthogonality under the actual product Gaussian density. -/
theorem tensor_products_integral (a b : ι → ℕ) :
    (∫ x, standardDensity x * tensor a x * tensor b x) = if a = b then 1 else 0 := by
  classical
  simp_rw [weighted_product_formula]
  rw [integral_fintype_prod_volume_eq_prod (fun i (y : ℝ) =>
    HermiteGaussian.phi y * (HermiteGaussian.normalizedHe (a i)).eval y *
      (HermiteGaussian.normalizedHe (b i)).eval y)]
  simp_rw [HermiteGaussian.normalized_products_integral]
  by_cases h : a = b
  · subst b
    simp
  · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
    have hi : ∃ i, a i ≠ b i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- All multi-indices of total degree at most D, stored using finite
coordinate ranges. The extra bound selects total degree, not tensor degree. -/
def Index (ι : Type*) [Fintype ι] (D : ℕ) :=
  {a : ι → Fin (D + 1) // ∑ i, (a i).val ≤ D}

instance (D : ℕ) : Fintype (Index ι D) := by
  classical
  exact inferInstanceAs (Fintype {a : ι → Fin (D + 1) // ∑ i, (a i).val ≤ D})
instance (D : ℕ) : DecidableEq (Index ι D) := Classical.decEq _

def zeroIndex (D : ℕ) : Index ι D := ⟨fun _ => 0, by simp⟩
instance (D : ℕ) : Nonempty (Index ι D) := ⟨zeroIndex D⟩

def degrees {D : ℕ} (a : Index ι D) : ι → ℕ := fun i => (a.val i).val

theorem degrees_injective {D : ℕ} : Function.Injective (degrees (ι := ι) (D := D)) := by
  intro a b h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun h i

theorem total_degree_le {D : ℕ} (a : Index ι D) : ∑ i, degrees a i ≤ D := a.property

/-- The actual total-degree multivariate Hermite model. All weighted
integrability, orthogonality, and constant-feature obligations are discharged. -/
def standardReferences (J : Type*) [Fintype J] (D : ℕ) :
    OrthonormalReferences (volume : Measure (ι → ℝ)) J (Index ι D) where
  reference := fun _ => standardDensity
  feature := fun _ x a => tensor (degrees a) x
  products_integrable := fun _ a b => tensor_products_integrable (degrees a) (degrees b)
  orthonormal := by
    intro j a b
    simpa only [degrees_injective.eq_iff] using tensor_products_integral (degrees a) (degrees b)
  constantIndex := zeroIndex D
  constantFeature := by
    intro j x
    exact tensor_zero x

end GMM.TensorHermite

end

/-! ## AffineHermite -/
noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators

namespace GMM.AffineHermite

section Pullback

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  (e : X ≃ᵐ X) (c : ℝ) (hc : 0 < c)
  (hmap : μ.map e = ENNReal.ofReal c⁻¹ • μ)

include hc hmap in
theorem integral_scaled_pullback (f : X → ℝ) :
    (∫ x, c * f (e x) ∂μ) = ∫ x, f x ∂μ := by
  rw [integral_const_mul, ← integral_map_equiv e, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

include hmap in
theorem integrable_scaled_pullback {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => c * f (e x)) μ := by
  apply Integrable.const_mul _ c
  change Integrable (f ∘ e) μ
  apply (integrable_map_equiv e f).mp
  rw [hmap]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- Pulling a density through a proved constant-Jacobian equivalence. -/
def densityPullback (p : Density μ) : Density μ where
  toFun x := c * p (e x)
  nonneg x := mul_nonneg hc.le (p.nonneg _)
  integrable := integrable_scaled_pullback e c hmap p.integrable
  mass_one := by rw [integral_scaled_pullback e c hc hmap]; exact p.mass_one

end Pullback

variable {ι : Type*} [Fintype ι]

/-- A whitening map with an arbitrary invertible linear part. -/
def whitening (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  (Homeomorph.addRight (-m)).toMeasurableEquiv.trans
    A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

@[simp] theorem whitening_apply (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (m x : ι → ℝ) : whitening A m x = A (x - m) := by
  simp [whitening, sub_eq_add_neg]

def jacobian (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : ℝ :=
  |LinearMap.det (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|

omit [Fintype ι] in
theorem jacobian_pos (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : 0 < jacobian A := by
  exact abs_pos.mpr A.isUnit_det'.ne_zero

/-- The volume scaling is derived from the determinant change-of-variables
theorem, with translation accounted for exactly. -/
theorem map_whitening (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) :
    (volume : Measure (ι → ℝ)).map (whitening A m) =
      ENNReal.ofReal (jacobian A)⁻¹ • volume := by
  have hfun : (whitening A m : (ι → ℝ) → (ι → ℝ)) =
      (A : (ι → ℝ) → (ι → ℝ)) ∘ (fun x => x + -m) := rfl
  have hA : Measurable (A : (ι → ℝ) → (ι → ℝ)) :=
    A.toContinuousLinearEquiv.continuous.measurable
  rw [hfun, ← Measure.map_map hA (by fun_prop), map_add_right_eq_self]
  simpa only [jacobian, abs_inv, LinearEquiv.coe_coe] using
    Real.map_linearMap_volume_pi_eq_smul_volume_pi A.isUnit_det'.ne_zero

/-- A nondegenerate Gaussian density expressed by its whitening map.
Its covariance is `(Aᵀ A)⁻¹`; no diagonal-covariance restriction is imposed. -/
def gaussianDensity (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) :
    Density (volume : Measure (ι → ℝ)) :=
  densityPullback (whitening A m) (jacobian A) (jacobian_pos A) (map_whitening A m)
    TensorHermite.standardDensity

theorem gaussianDensity_formula (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (m x : ι → ℝ) :
    gaussianDensity A m x = jacobian A * ∏ i, HermiteGaussian.phi (A (x - m) i) := by
  simp only [gaussianDensity, densityPullback, TensorHermite.standardDensity, whitening_apply]

theorem gaussianDensity_pos (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m x : ι → ℝ) :
    0 < gaussianDensity A m x :=
  mul_pos (jacobian_pos A) (TensorHermite.standardDensity_pos _)

/-- Arbitrary affine, total-degree Hermite references. Every reference has
its own mean and invertible whitening matrix; orthonormality is proved. -/
def references (J : Type*) [Fintype J] (D : ℕ)
    (A : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ) :
    OrthonormalReferences (volume : Measure (ι → ℝ)) J (TensorHermite.Index ι D) where
  reference j := gaussianDensity (A j) (m j)
  feature j x a := TensorHermite.tensor (TensorHermite.degrees a) (whitening (A j) (m j) x)
  products_integrable := by
    intro j a b
    have h := integrable_scaled_pullback (whitening (A j) (m j)) (jacobian (A j))
      (map_whitening (A j) (m j))
      (TensorHermite.tensor_products_integrable (TensorHermite.degrees a) (TensorHermite.degrees b))
    simpa only [gaussianDensity, densityPullback, mul_assoc] using h
  orthonormal := by
    intro j a b
    have h := integral_scaled_pullback (whitening (A j) (m j)) (jacobian (A j))
      (jacobian_pos (A j)) (map_whitening (A j) (m j))
      (fun x => TensorHermite.standardDensity x * TensorHermite.tensor (TensorHermite.degrees a) x *
        TensorHermite.tensor (TensorHermite.degrees b) x)
    rw [TensorHermite.tensor_products_integral] at h
    simpa only [gaussianDensity, densityPullback, mul_assoc,
      TensorHermite.degrees_injective.eq_iff] using h
  constantIndex := TensorHermite.zeroIndex D
  constantFeature := by intro j x; exact TensorHermite.tensor_zero _

end GMM.AffineHermite

end

/-! ## FeatureDimension -/
noncomputable section

open scoped BigOperators

namespace GMM.TensorHermite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding the unused degree as one slack coordinate gives an exact
stars-and-bars equivalence. -/
def indexSlackEquiv (D : ℕ) :
    Index ι D ≃ {a : Option ι → ℕ // ∑ i, a i = D} where
  toFun a := ⟨fun o => o.elim (D - ∑ i, degrees a i) (degrees a), by
    simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, degrees] using
      Nat.sub_add_cancel a.property⟩
  invFun a := ⟨fun i => ⟨a.val (some i), by
      have h : a.val (some i) ≤ ∑ j, a.val j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ (some i))
      rw [a.property] at h
      exact Nat.lt_succ_of_le h⟩, by
    have h := a.property
    rw [Fintype.sum_option] at h
    dsimp
    omega⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  right_inv a := by
    apply Subtype.ext
    funext o
    cases o with
    | none =>
      change D - (∑ i, a.val (some i)) = a.val none
      have h := a.property
      rw [Fintype.sum_option] at h
      omega
    | some i => rfl

def indexEquivSym (D : ℕ) : Index ι D ≃ Sym (Option ι) D :=
  (indexSlackEquiv D).trans (Sym.equivNatSumOfFintype (Option ι) D).symm

/-- The exact feature count in the manuscript: N = binomial(d+D,D). -/
theorem card_index (D : ℕ) :
    Fintype.card (Index ι D) = (Fintype.card ι + D).choose D := by
  rw [Fintype.card_congr (indexEquivSym (ι := ι) D), Sym.card_sym_eq_choose]
  simp [Fintype.card_option, Nat.add_comm]

end GMM.TensorHermite

end

/-! ## GaussianMoments -/
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

set_option backward.isDefEq.respectTransparency false

namespace GMM.GaussianMoments

/-- The scalar standard Gaussian has fourth moment three. This is derived
from its proved moment-generating function, not assumed as a moment axiom. -/
theorem integral_fourth_stdGaussian :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  have h1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => t * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_exp (by fun_prop)]
    simp
    ring
  have h2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    simp
    ring
  have h3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    simp
    ring
  have h4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1,
      deriv_fun_add (by fun_prop) (by fun_prop)]
    simp
    ring
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
    (μ := gaussianReal 0 1) (by simp) 4
  simp only [mgf_fun_id_gaussianReal, zero_mul, NNReal.coe_one, one_mul,
    zero_add] at hm
  rw [show 4 = 3 + 1 by rfl, iteratedDeriv_succ,
    show 3 = 2 + 1 by rfl, iteratedDeriv_succ,
    show 2 = 1 + 1 by rfl, iteratedDeriv_succ,
    iteratedDeriv_one, h1, h2, h3, h4] at hm
  simpa using hm.symm



/-- Every natural power is integrable under the scalar standard Gaussian. -/
theorem integrable_pow_stdGaussian (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) n

@[simp] theorem integral_sq_stdGaussian :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

@[simp] theorem integral_cube_stdGaussian :
    (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1) = 0 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h := integral_map (μ := gaussianReal 0 1) (f := fun x : ℝ => x ^ 3)
    (φ := fun x : ℝ => -x) (by fun_prop) (by fun_prop)
  rw [hmap] at h
  have hx : (fun x : ℝ => (-x) ^ 3) = fun x => -(x ^ 3) := by
    funext x
    ring
  rw [hx, integral_neg] at h
  linarith

/-- Exact integration of a real polynomial of degree at most four. -/
theorem integral_quartic (a b c d e : ℝ) :
    (∫ x : ℝ, a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e
      ∂gaussianReal 0 1) = 3 * a + c + e := by
  have h4 := (integrable_pow_stdGaussian 4).const_mul a
  have h3 := (integrable_pow_stdGaussian 3).const_mul b
  have h2 := (integrable_pow_stdGaussian 2).const_mul c
  have h1 : Integrable (fun x : ℝ => d * x) (gaussianReal 0 1) := by
    simpa using (integrable_pow_stdGaussian 1).const_mul d
  rw [integral_add (((h4.fun_add h3).fun_add h2).fun_add h1) (integrable_const e),
    integral_add ((h4.fun_add h3).fun_add h2) h1, integral_add (h4.fun_add h3) h2,
    integral_add h4 h3]
  simp [integral_const_mul, integral_fourth_stdGaussian]
  rw [integral_const_mul, integral_id_gaussianReal]
  ring

/-- A centered scalar quadratic plus a linear term. -/
def scalarQuadratic (c η x : ℝ) : ℝ := c / 2 * (x ^ 2 - 1) + η * x

theorem scalarQuadratic_integrable (c η : ℝ) :
    Integrable (scalarQuadratic c η) (gaussianReal 0 1) := by
  exact (((integrable_pow_stdGaussian 2).sub (integrable_const 1)).const_mul (c / 2)).add
    (by simpa using (integrable_pow_stdGaussian 1).const_mul η)

theorem scalarQuadratic_mean (c η : ℝ) :
    (∫ x, scalarQuadratic c η x ∂gaussianReal 0 1) = 0 := by
  convert integral_quartic 0 0 (c / 2) η (-c / 2) using 1
  · congr 1
    funext x
    dsimp [scalarQuadratic]
    ring
  · ring

theorem scalarQuadratic_sq_integrable (c η : ℝ) :
    Integrable (fun x => scalarQuadratic c η x ^ 2) (gaussianReal 0 1) := by
  have h := ((((integrable_pow_stdGaussian 4).const_mul (c ^ 2 / 4)).add
    ((integrable_pow_stdGaussian 3).const_mul (c * η))).add
    ((integrable_pow_stdGaussian 2).const_mul (η ^ 2 - c ^ 2 / 2))).add
    ((integrable_pow_stdGaussian 1).const_mul (-c * η))
  convert h.add (integrable_const (c ^ 2 / 4)) using 1
  funext x
  dsimp [scalarQuadratic]
  ring

theorem scalarQuadratic_memLp_two (c η : ℝ) :
    MemLp (scalarQuadratic c η) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq ?_).2 (scalarQuadratic_sq_integrable c η)
  unfold scalarQuadratic
  fun_prop

/-- The cubic cross term vanishes, leaving half the squared quadratic
coefficient plus the squared linear coefficient. -/
theorem scalarQuadratic_second_moment (c η : ℝ) :
    (∫ x, scalarQuadratic c η x ^ 2 ∂gaussianReal 0 1) = c ^ 2 / 2 + η ^ 2 := by
  convert integral_quartic (c ^ 2 / 4) (c * η) (η ^ 2 - c ^ 2 / 2)
    (-c * η) (c ^ 2 / 4) using 1
  · congr 1
    funext x
    dsimp [scalarQuadratic]
    ring
  · ring

theorem scalarQuadratic_variance (c η : ℝ) :
    variance (scalarQuadratic c η) (gaussianReal 0 1) = c ^ 2 / 2 + η ^ 2 := by
  rw [variance_eq_sub (scalarQuadratic_memLp_two c η)]
  simpa [scalarQuadratic_mean] using scalarQuadratic_second_moment c η

section FiniteCoordinates

variable {ι : Type*} [Fintype ι]

/-- Actual finite product of independent standard normal coordinates. -/
def standardGaussian : Measure (ι → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)

instance : IsProbabilityMeasure (standardGaussian (ι := ι)) := by
  unfold standardGaussian
  infer_instance

/-- Diagonal centered quadratic plus an arbitrary linear form. -/
def diagonalQuadratic (c η : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, scalarQuadratic (c i) (η i) (x i)

theorem diagonalQuadratic_memLp_two (c η : ι → ℝ) :
    MemLp (diagonalQuadratic c η) 2 (standardGaussian (ι := ι)) := by
  unfold diagonalQuadratic standardGaussian
  exact memLp_finsetSum _ fun i _ =>
    (scalarQuadratic_memLp_two (c i) (η i)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)

theorem diagonalQuadratic_mean (c η : ι → ℝ) :
    (∫ x, diagonalQuadratic c η x ∂standardGaussian (ι := ι)) = 0 := by
  unfold diagonalQuadratic standardGaussian
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_comp_eval (scalarQuadratic_integrable (c i) (η i)).aestronglyMeasurable,
      scalarQuadratic_mean]
  · exact fun i _ => integrable_comp_eval (scalarQuadratic_integrable (c i) (η i))

/-- A fully instantiated independent-Gaussian variance identity for every
finite number of diagonal quadratic and linear terms. -/
theorem diagonalQuadratic_variance (c η : ι → ℝ) :
    variance (diagonalQuadratic c η) standardGaussian =
      ∑ i, (c i ^ 2 / 2 + η i ^ 2) := by
  have hv := variance_sum_pi (fun i => scalarQuadratic_memLp_two (c i) (η i))
  have heq : (∑ i, fun x : ι → ℝ => scalarQuadratic (c i) (η i) (x i)) =
      diagonalQuadratic c η := by
    funext x
    simp [diagonalQuadratic]
  rw [heq] at hv
  simpa only [standardGaussian, scalarQuadratic_variance] using hv

/-- Exact second moment, including a nonzero constant, for the diagonal
quadratic Gaussian expression. No moment or independence hypotheses remain. -/
theorem diagonal_quadratic_second_moment (a : ℝ) (c η : ι → ℝ) :
    (∫ x, (a + diagonalQuadratic c η x) ^ 2 ∂standardGaussian) =
      a ^ 2 + (1 / 2 : ℝ) * (∑ i, c i ^ 2) + ∑ i, η i ^ 2 := by
  have hmem := (memLp_const a (μ := standardGaussian (ι := ι)) (p := 2)).add
    (diagonalQuadratic_memLp_two c η)
  have hmean : (∫ x, a + diagonalQuadratic c η x ∂standardGaussian) = a := by
    rw [integral_add (integrable_const a)
      ((diagonalQuadratic_memLp_two c η).integrable (by norm_num))]
    simp [diagonalQuadratic_mean]
  have hv := variance_eq_sub hmem
  have hadd : ((fun _ : ι → ℝ => a) + diagonalQuadratic c η) =
      (fun x => a + diagonalQuadratic c η x) := by
    funext x
    rfl
  rw [hadd] at hv
  simp only [Pi.pow_apply] at hv
  rw [variance_const_add (diagonalQuadratic_memLp_two c η).aestronglyMeasurable,
    diagonalQuadratic_variance] at hv
  change (∑ i, (c i ^ 2 / 2 + η i ^ 2)) =
    (∫ x, (a + diagonalQuadratic c η x) ^ 2 ∂standardGaussian) -
      (∫ x, a + diagonalQuadratic c η x ∂standardGaussian) ^ 2 at hv
  rw [hmean, Finset.sum_add_distrib, ← Finset.sum_div] at hv
  linarith



/-- Coordinates of the product measure are independent, by construction. -/
theorem coordinates_independent :
    iIndepFun (fun i : ι => fun x : ι → ℝ => x i) standardGaussian :=
  iIndepFun_pi (X := fun _ : ι => id) (fun _ => aemeasurable_id)

theorem coordinate_memLp (i : ι) (p : ℝ≥0) :
    MemLp (fun x : ι → ℝ => x i) p standardGaussian :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) p).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)

@[simp] theorem coordinate_mean (i : ι) :
    (∫ x : ι → ℝ, x i ∂standardGaussian) = 0 := by
  simp [standardGaussian, integral_eval]

@[simp] theorem coordinate_sq_mean (i : ι) :
    (∫ x : ι → ℝ, x i ^ 2 ∂standardGaussian) = 1 := by
  unfold standardGaussian
  rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x ^ 2) (by fun_prop)]
  exact integral_sq_stdGaussian

@[simp] theorem coordinate_fourth_mean (i : ι) :
    (∫ x : ι → ℝ, x i ^ 4 ∂standardGaussian) = 3 := by
  unfold standardGaussian
  rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x ^ 4) (by fun_prop)]
  exact integral_fourth_stdGaussian

/-- Second coordinate moments, with the Kronecker delta shown explicitly. -/
theorem coordinate_pair_mean [DecidableEq ι] (i j : ι) :
    (∫ x : ι → ℝ, x i * x j ∂standardGaussian) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp [← pow_two]
  · rw [(coordinates_independent.indepFun hij).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
    simp [hij]

/-- Global sign symmetry of independent centered Gaussian coordinates. -/
theorem standardGaussian_map_neg :
    (standardGaussian (ι := ι)).map (fun x : ι → ℝ => fun i => -x i) = standardGaussian := by
  unfold standardGaussian
  rw [Measure.pi_map_pi (fun _ => (measurable_neg : Measurable fun x : ℝ => -x).aemeasurable)]
  congr 1
  funext i
  simp [gaussianReal_map_neg]

/-- All third coordinate moments vanish, including repeated indices. -/
theorem coordinate_triple_mean (i j k : ι) :
    (∫ x : ι → ℝ, x i * x j * x k ∂standardGaussian) = 0 := by
  have h := integral_map (μ := standardGaussian (ι := ι))
    (f := fun x : ι → ℝ => x i * x j * x k)
    (φ := fun x : ι → ℝ => fun i => -x i)
    ((Measurable.of_eval fun i => (measurable_pi_apply i).neg).aemeasurable) (by fun_prop)
  rw [standardGaussian_map_neg] at h
  have heq : (fun x : ι → ℝ => -x i * -x j * -x k) =
      fun x => -(x i * x j * x k) := by funext x; ring
  rw [heq, integral_neg] at h
  linarith

theorem coordinate_pair_memLp_two (i j : ι) :
    MemLp (fun x : ι → ℝ => x i * x j) 2 standardGaussian := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hi : MemLp (fun x : ι → ℝ => x i) 4 standardGaussian := by
    simpa using coordinate_memLp i 4
  have hj : MemLp (fun x : ι → ℝ => x j) 4 standardGaussian := by
    simpa using coordinate_memLp j 4
  exact hi.fun_mul hj

theorem coordinate_powers_product (i j : ι) (hij : i ≠ j) (m n : ℕ) :
    (∫ x : ι → ℝ, x i ^ m * x j ^ n ∂standardGaussian) =
      (∫ x : ι → ℝ, x i ^ m ∂standardGaussian) *
        (∫ x : ι → ℝ, x j ^ n ∂standardGaussian) := by
  have hind := (coordinates_independent.indepFun hij).comp
    (φ := fun x : ℝ => x ^ m) (ψ := fun x : ℝ => x ^ n) (by fun_prop) (by fun_prop)
  have h := hind.integral_fun_mul_eq_mul_integral
    ((measurable_id.pow_const m).comp (measurable_pi_apply i)).aestronglyMeasurable
    ((measurable_id.pow_const n).comp (measurable_pi_apply j)).aestronglyMeasurable
  simpa only [Function.comp_def] using h

/-- A repeated-coordinate fourth moment; the formula covers all coincidences. -/
theorem coordinate_repeated_fourth [DecidableEq ι] (i j k : ι) :
    (∫ x : ι → ℝ, x i ^ 2 * x j * x k ∂standardGaussian) =
      (if j = k then 1 else 0) +
        2 * (if i = j then 1 else 0) * (if i = k then 1 else 0) := by
  by_cases hjk : j = k
  · subst k
    by_cases hij : i = j
    · subst j
      have heq : (fun x : ι → ℝ => x i ^ 2 * x i * x i) =
          fun x => x i ^ 4 := by funext x; ring
      rw [heq, coordinate_fourth_mean]
      norm_num
    · have heq : (fun x : ι → ℝ => x i ^ 2 * x j * x j) =
          fun x => x i ^ 2 * x j ^ 2 := by funext x; ring
      rw [heq, coordinate_powers_product i j hij 2 2]
      simp [hij]
  · by_cases hij : i = j
    · subst j
      have heq : (fun x : ι → ℝ => x i ^ 2 * x i * x k) =
          fun x => x i ^ 3 * x k ^ 1 := by funext x; ring
      rw [heq, coordinate_powers_product i k hjk 3 1]
      simp [hjk]
    · by_cases hik : i = k
      · subst k
        have heq : (fun x : ι → ℝ => x i ^ 2 * x j * x i) =
            fun x => x i ^ 3 * x j ^ 1 := by funext x; ring
        rw [heq, coordinate_powers_product i j hij 3 1]
        simp [hij, hjk]
      · have hind := coordinates_independent.indepFun_mul_mul
          (fun i => measurable_pi_apply i) i i j k hij hik hij hik
        have heq : (fun x : ι → ℝ => x i ^ 2 * x j * x k) =
            fun x => (x i * x i) * (x j * x k) := by funext x; ring
        rw [heq]
        have hv := hind.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
        simp only [Pi.mul_apply] at hv
        rw [hv]
        simp [coordinate_pair_mean, hij, hik, hjk]



/-- Wick's fourth-moment identity for actual independent standard Gaussians.
All equalities between the four indices are covered. -/
theorem coordinate_fourth_wick [DecidableEq ι] (i j k l : ι) :
    (∫ x : ι → ℝ, (x i * x j) * (x k * x l) ∂standardGaussian) =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  by_cases hij : i = j
  · subst j
    convert coordinate_repeated_fourth i k l using 1
    · congr 1; funext x; ring
    · simp only [ite_true]
      ring
  · by_cases hik : i = k
    · subst k
      convert coordinate_repeated_fourth i j l using 1
      · congr 1; funext x; ring
      · simp [hij, eq_comm]
    · by_cases hil : i = l
      · subst l
        convert coordinate_repeated_fourth i j k using 1
        · congr 1; funext x; ring
        · simp [hij, hik, eq_comm]
      · by_cases hjk : j = k
        · subst k
          convert coordinate_repeated_fourth j i l using 1
          · congr 1; funext x; ring
          · simp [hij, hil, eq_comm]
        · by_cases hjl : j = l
          · subst l
            convert coordinate_repeated_fourth j i k using 1
            · congr 1; funext x; ring
            · simp [hij, hik, eq_comm]
          · by_cases hkl : k = l
            · subst l
              convert coordinate_repeated_fourth k i j using 1
              · congr 1; funext x; ring
              · simp [hij, hik, hjk, eq_comm]
            · have hind := coordinates_independent.indepFun_mul_mul
                (fun i => measurable_pi_apply i) i j k l hik hil hjk hjl
              have hv := hind.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
              simp only [Pi.mul_apply] at hv
              rw [hv]
              simp [coordinate_pair_mean, hij, hik, hil, hjk, hjl, hkl]

/-- Covariances of Gaussian coordinate products are exactly the two cross
pairings in Wick's formula. -/
theorem coordinate_pair_covariance [DecidableEq ι] (i j k l : ι) :
    covariance (fun x : ι → ℝ => x i * x j) (fun x => x k * x l) standardGaussian =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  rw [covariance_eq_sub (coordinate_pair_memLp_two i j) (coordinate_pair_memLp_two k l)]
  simp only [Pi.mul_apply]
  rw [coordinate_fourth_wick, coordinate_pair_mean, coordinate_pair_mean]
  ring

/-- A Gaussian coordinate product has zero covariance with every coordinate. -/
theorem coordinate_pair_linear_covariance [DecidableEq ι] (i j k : ι) :
    covariance (fun x : ι → ℝ => x i * x j) (fun x => x k) standardGaussian = 0 := by
  have hk : MemLp (fun x : ι → ℝ => x k) 2 standardGaussian := by
    simpa using coordinate_memLp k 2
  rw [covariance_eq_sub (coordinate_pair_memLp_two i j) hk]
  simp only [Pi.mul_apply]
  rw [coordinate_triple_mean, coordinate_mean]
  ring



/-- The quadratic form, written as a finite sum so that its norm conventions
are independent of the choice of a matrix norm. -/
def quadratic (C : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ ij : ι × ι, C ij.1 ij.2 * (x ij.1 * x ij.2)

def linear (η : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, η i * x i

theorem quadratic_memLp_two (C : ι → ι → ℝ) :
    MemLp (quadratic C) 2 standardGaussian := by
  unfold quadratic
  exact memLp_finsetSum _ fun ij _ =>
    (coordinate_pair_memLp_two ij.1 ij.2).const_mul (C ij.1 ij.2)

theorem linear_eq_diagonalQuadratic (η : ι → ℝ) :
    linear η = diagonalQuadratic (fun _ => 0) η := by
  funext x
  simp [linear, diagonalQuadratic, scalarQuadratic]

theorem linear_memLp_two (η : ι → ℝ) : MemLp (linear η) 2 standardGaussian := by
  rw [linear_eq_diagonalQuadratic]
  exact diagonalQuadratic_memLp_two _ _

@[simp] theorem linear_mean (η : ι → ℝ) :
    (∫ x, linear η x ∂standardGaussian) = 0 := by
  rw [linear_eq_diagonalQuadratic, diagonalQuadratic_mean]

@[simp] theorem linear_variance (η : ι → ℝ) :
    variance (linear η) standardGaussian = ∑ i, η i ^ 2 := by
  rw [linear_eq_diagonalQuadratic, diagonalQuadratic_variance]
  simp

/-- Gaussian quadratic expectation is the trace, with no symmetry needed. -/
theorem quadratic_mean [DecidableEq ι] (C : ι → ι → ℝ) :
    (∫ x, quadratic C x ∂standardGaussian) = ∑ i, C i i := by
  unfold quadratic
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, coordinate_pair_mean]
    simp [Fintype.sum_prod_type]
  · exact fun ij _ => ((coordinate_pair_memLp_two ij.1 ij.2).const_mul
      (C ij.1 ij.2)).integrable (by norm_num)

/-- The complete Gaussian quadratic variance formula. Symmetry is not needed
for this intermediate identity. -/
theorem quadratic_variance [DecidableEq ι] (C : ι → ι → ℝ) :
    variance (quadratic C) standardGaussian =
      ∑ i, ∑ j, (C i j ^ 2 + C i j * C j i) := by
  unfold quadratic
  rw [variance_fun_sum (fun ij : ι × ι => (coordinate_pair_memLp_two ij.1 ij.2).const_mul
    (C ij.1 ij.2))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    coordinate_pair_covariance]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_add, Finset.sum_add_distrib]
  simp [mul_ite, ← pow_two]

/-- A symmetric quadratic form has variance twice its squared Frobenius norm. -/
theorem symmetric_quadratic_variance [DecidableEq ι] (C : ι → ι → ℝ)
    (hC : ∀ i j, C i j = C j i) :
    variance (quadratic C) standardGaussian = 2 * ∑ i, ∑ j, C i j ^ 2 := by
  rw [quadratic_variance]
  have heq : (∑ i, ∑ j, (C i j ^ 2 + C i j * C j i)) =
      ∑ i, ∑ j, 2 * C i j ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← hC i j]
    ring
  rw [heq]
  simp [Finset.mul_sum]

/-- Odd Gaussian moments make every quadratic form uncorrelated with every
linear form, independently of the quadratic matrix's symmetry. -/
theorem quadratic_linear_covariance [DecidableEq ι] (C : ι → ι → ℝ) (η : ι → ℝ) :
    covariance (quadratic C) (linear η) standardGaussian = 0 := by
  unfold quadratic linear
  rw [covariance_fun_sum_fun_sum
    (fun ij : ι × ι => (coordinate_pair_memLp_two ij.1 ij.2).const_mul (C ij.1 ij.2))
    (fun i => (show MemLp (fun x : ι → ℝ => x i) 2 standardGaussian by
      simpa using coordinate_memLp i 2).const_mul (η i))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    coordinate_pair_linear_covariance]
  simp



/-- Half the centered quadratic form appearing in Gaussian log likelihoods. -/
def centeredQuadratic (C : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (quadratic C x - ∑ i, C i i)

theorem centeredQuadratic_memLp_two (C : ι → ι → ℝ) :
    MemLp (centeredQuadratic C) 2 standardGaussian := by
  exact ((quadratic_memLp_two C).sub (memLp_const (∑ i, C i i))).const_mul (1 / 2)

@[simp] theorem centeredQuadratic_mean [DecidableEq ι] (C : ι → ι → ℝ) :
    (∫ x, centeredQuadratic C x ∂standardGaussian) = 0 := by
  unfold centeredQuadratic
  rw [integral_const_mul, integral_sub
    ((quadratic_memLp_two C).integrable (by norm_num)) (integrable_const _), quadratic_mean]
  simp

theorem centeredQuadratic_variance [DecidableEq ι] (C : ι → ι → ℝ)
    (hC : ∀ i j, C i j = C j i) :
    variance (centeredQuadratic C) standardGaussian =
      (1 / 2 : ℝ) * ∑ i, ∑ j, C i j ^ 2 := by
  unfold centeredQuadratic
  rw [variance_const_mul, variance_sub_const (quadratic_memLp_two C).aestronglyMeasurable,
    symmetric_quadratic_variance C hC]
  ring

@[simp] theorem centeredQuadratic_linear_covariance [DecidableEq ι]
    (C : ι → ι → ℝ) (η : ι → ℝ) :
    covariance (centeredQuadratic C) (linear η) standardGaussian = 0 := by
  unfold centeredQuadratic
  rw [covariance_const_mul_left,
    covariance_sub_const_left ((quadratic_memLp_two C).integrable (by norm_num)),
    quadratic_linear_covariance]
  ring

/-- The constant, centered quadratic, and linear decomposition of a Gaussian
log likelihood. This definition is an actual polynomial on independent
standard Gaussian coordinates. -/
def quadraticLog (a : ℝ) (C : ι → ι → ℝ) (η : ι → ℝ) (x : ι → ℝ) : ℝ :=
  a + (centeredQuadratic C x + linear η x)

theorem quadraticLog_memLp_two (a : ℝ) (C : ι → ι → ℝ) (η : ι → ℝ) :
    MemLp (quadraticLog a C η) 2 standardGaussian := by
  exact (memLp_const a).add ((centeredQuadratic_memLp_two C).add (linear_memLp_two η))

@[simp] theorem quadraticLog_mean [DecidableEq ι]
    (a : ℝ) (C : ι → ι → ℝ) (η : ι → ℝ) :
    (∫ x, quadraticLog a C η x ∂standardGaussian) = a := by
  unfold quadraticLog
  rw [integral_add (integrable_const a)
    (((centeredQuadratic_memLp_two C).integrable (by norm_num)).fun_add
      ((linear_memLp_two η).integrable (by norm_num)))]
  rw [integral_add ((centeredQuadratic_memLp_two C).integrable (by norm_num))
    ((linear_memLp_two η).integrable (by norm_num))]
  simp

theorem quadraticLog_variance [DecidableEq ι]
    (a : ℝ) (C : ι → ι → ℝ) (η : ι → ℝ) (hC : ∀ i j, C i j = C j i) :
    variance (quadraticLog a C η) standardGaussian =
      (1 / 2 : ℝ) * (∑ i, ∑ j, C i j ^ 2) + ∑ i, η i ^ 2 := by
  unfold quadraticLog
  have hs : MemLp (fun x => centeredQuadratic C x + linear η x) 2 standardGaussian :=
    (centeredQuadratic_memLp_two C).add (linear_memLp_two η)
  rw [variance_const_add hs.aestronglyMeasurable,
    variance_fun_add (centeredQuadratic_memLp_two C) (linear_memLp_two η),
    centeredQuadratic_variance C hC, centeredQuadratic_linear_covariance, linear_variance]
  ring

/-- The general symmetric-matrix Gaussian log-moment identity.

The squared quadratic coefficient is the explicit sum of squares (Frobenius
norm squared), and the linear coefficient is the explicit Euclidean squared
norm. Gaussian fourth moments, independence, and vanishing odd moments are
all proved above; none is a hypothesis of this theorem. -/
theorem quadraticLog_second_moment [DecidableEq ι]
    (a : ℝ) (C : ι → ι → ℝ) (η : ι → ℝ) (hC : ∀ i j, C i j = C j i) :
    (∫ x, quadraticLog a C η x ^ 2 ∂standardGaussian) =
      a ^ 2 + (1 / 2 : ℝ) * (∑ i, ∑ j, C i j ^ 2) + ∑ i, η i ^ 2 := by
  have hv := variance_eq_sub (quadraticLog_memLp_two a C η)
  simp only [Pi.pow_apply] at hv
  rw [quadraticLog_variance a C η hC, quadraticLog_mean] at hv
  linarith

/-- An explicit formula version, directly matching the usual standard-normal
quadratic/linear decomposition of Gaussian log likelihoods. -/
theorem symmetric_quadratic_linear_second_moment [DecidableEq ι]
    (a : ℝ) (C : ι → ι → ℝ) (η : ι → ℝ) (hC : ∀ i j, C i j = C j i) :
    (∫ x, (a + (1 / 2 : ℝ) *
        ((∑ i, ∑ j, C i j * x i * x j) - ∑ i, C i i) +
          ∑ i, η i * x i) ^ 2 ∂standardGaussian) =
      a ^ 2 + (1 / 2 : ℝ) * (∑ i, ∑ j, C i j ^ 2) + ∑ i, η i ^ 2 := by
  convert quadraticLog_second_moment a C η hC using 1
  congr 1
  funext x
  simp only [quadraticLog, centeredQuadratic, quadratic, linear, Fintype.sum_prod_type,
    mul_assoc]
  ring

end FiniteCoordinates

end GMM.GaussianMoments

end

/-! ## RelativeGaussian -/
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace GMM.RelativeGaussian

/-- Exact logarithm of the ordinary positive scalar Gaussian density. -/
theorem log_gaussianPDFReal (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) =
      -(Real.log (2 * Real.pi) + Real.log (v : ℝ)) / 2 -
        (x - m) ^ 2 / (2 * v) := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  unfold gaussianPDFReal
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv,
    Real.log_exp, Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hvpos.ne']
  ring

/-- Scalar log likelihood relative to the standard Gaussian. -/
def scalarLogRatio (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.log (gaussianPDFReal m v x / gaussianPDFReal 0 1 x)

theorem scalarLogRatio_formula (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    scalarLogRatio m v x =
      (1 / 2 : ℝ) * (x ^ 2 - (x - m) ^ 2 / v - Real.log (v : ℝ)) := by
  unfold scalarLogRatio
  rw [Real.log_div (gaussianPDFReal_pos m v x hv).ne'
    (gaussianPDFReal_pos 0 1 x (by norm_num)).ne',
    log_gaussianPDFReal m v hv x, log_gaussianPDFReal 0 1 (by norm_num) x]
  simp only [NNReal.coe_one, Real.log_one, add_zero, sub_zero, mul_one]
  ring

/-- Evaluating the true Gaussian log-density ratio on an affine standard
normal produces the centered quadratic-plus-linear expression. -/
theorem scalarLogRatio_affine (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ) :
    scalarLogRatio m v (m + Real.sqrt (v : ℝ) * z) =
      (1 / 2 : ℝ) * ((v : ℝ) - 1 - Real.log (v : ℝ) + m ^ 2) +
        GaussianMoments.scalarQuadratic ((v : ℝ) - 1)
          (m * Real.sqrt (v : ℝ)) z := by
  rw [scalarLogRatio_formula m v hv]
  have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  unfold GaussianMoments.scalarQuadratic
  field_simp
  ring_nf
  simp only [Real.sq_sqrt v.coe_nonneg]
  ring

/-- The usual affine transform actually has the claimed scalar Gaussian law. -/
theorem gaussianReal_map_affine (m : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z : ℝ => m + Real.sqrt (v : ℝ) * z) =
      gaussianReal m v := by
  have hv : (⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    apply NNReal.coe_injective
    exact Real.sq_sqrt v.coe_nonneg
  have heq : (fun z : ℝ => m + Real.sqrt (v : ℝ) * z) =
      (fun x : ℝ => m + x) ∘ (fun z => Real.sqrt (v : ℝ) * z) := rfl
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  simp

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- The ordinary diagonal multivariate Gaussian density, as a product of
mathlib's normalized scalar Gaussian densities. -/
def diagonalPDF (m : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (m i) (v i) (x i)

@[fun_prop] theorem diagonalPDF_measurable (m : ι → ℝ) (v : ι → ℝ≥0) :
    Measurable (diagonalPDF m v) := by
  unfold diagonalPDF
  fun_prop

theorem diagonalPDF_pos (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (x : ι → ℝ) :
    0 < diagonalPDF m v x := by
  exact Finset.prod_pos fun i _ => gaussianPDFReal_pos (m i) (v i) (x i) (hv i)

theorem diagonalPDF_integrable (m : ι → ℝ) (v : ι → ℝ≥0) :
    Integrable (diagonalPDF m v) (volume : Measure (ι → ℝ)) := by
  exact Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (m i) (v i))

theorem diagonalPDF_integral_one (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    (∫ x, diagonalPDF m v x) = 1 := by
  unfold diagonalPDF
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one _ (hv _)]

/-- A normalized nonnegative Gaussian density certified relative to Lebesgue
measure. No normalization is assumed. -/
def diagonalDensity (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Density (volume : Measure (ι → ℝ)) where
  toFun := diagonalPDF m v
  nonneg := fun x => (diagonalPDF_pos m v hv x).le
  integrable := diagonalPDF_integrable m v
  mass_one := diagonalPDF_integral_one m v hv

/-- The corresponding product of actual scalar Gaussian probability laws. -/
def diagonalGaussian (m : ι → ℝ) (v : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi (fun i => gaussianReal (m i) (v i))

instance (m : ι → ℝ) (v : ι → ℝ≥0) : IsProbabilityMeasure (diagonalGaussian m v) := by
  unfold diagonalGaussian
  infer_instance


/-- The product of scalar Gaussian laws has exactly the displayed positive
product PDF with respect to product Lebesgue measure. -/
theorem diagonalGaussian_eq_withDensity (m : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) :
    diagonalGaussian m v = (volume : Measure (ι → ℝ)).withDensity
      (fun x => ENNReal.ofReal (diagonalPDF m v x)) := by
  unfold diagonalGaussian
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (diagonalPDF_integrable m v).restrict
      (ae_of_all _ (fun x => (diagonalPDF_pos m v hv x).le))]
  change ENNReal.ofReal (∫ x, diagonalPDF m v x
    ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  unfold diagonalPDF
  rw [integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
      (gaussianPDFReal_nonneg (m i) (v i)))]
  apply Finset.prod_congr rfl
  intro i _
  exact (gaussianReal_apply_eq_integral (m i) (hv i) (s i)).symm

/-- Coordinatewise standard-normal reparameterization. -/
def affine (m : ι → ℝ) (v : ι → ℝ≥0) (z : ι → ℝ) : ι → ℝ :=
  fun i => m i + Real.sqrt (v i : ℝ) * z i

omit [Fintype ι] in
@[fun_prop] theorem affine_measurable (m : ι → ℝ) (v : ι → ℝ≥0) :
    Measurable (affine m v) := by
  unfold affine
  fun_prop

theorem standardGaussian_map_affine (m : ι → ℝ) (v : ι → ℝ≥0) :
    (GaussianMoments.standardGaussian (ι := ι)).map (affine m v) = diagonalGaussian m v := by
  unfold GaussianMoments.standardGaussian diagonalGaussian affine
  rw [Measure.pi_map_pi (f := fun i (x : ℝ) => m i + Real.sqrt (v i : ℝ) * x)
    (fun _ => (by fun_prop))]
  congr 1
  funext i
  exact gaussianReal_map_affine (m i) (v i)

/-- Actual logarithm of a ratio of Gaussian product PDFs. -/
def logRatio (m : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) : ℝ :=
  Real.log (diagonalPDF m v x / diagonalPDF (fun _ => 0) (fun _ => 1) x)

@[fun_prop] theorem logRatio_measurable (m : ι → ℝ) (v : ι → ℝ≥0) :
    Measurable (logRatio m v) := by
  unfold logRatio
  fun_prop

def diagonalKL (m : ι → ℝ) (v : ι → ℝ≥0) : ℝ :=
  ∑ i, (1 / 2 : ℝ) * ((v i : ℝ) - 1 - Real.log (v i : ℝ) + m i ^ 2)

theorem logRatio_eq_sum (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (x : ι → ℝ) :
    logRatio m v x = ∑ i, scalarLogRatio (m i) (v i) (x i) := by
  unfold logRatio
  rw [Real.log_div (diagonalPDF_pos m v hv x).ne'
    (diagonalPDF_pos (fun _ => 0) (fun _ => 1) (by simp) x).ne']
  unfold diagonalPDF
  rw [Real.log_prod (fun i _ => (gaussianPDFReal_pos (m i) (v i) (x i) (hv i)).ne'),
    Real.log_prod (fun i _ => (gaussianPDFReal_pos 0 1 (x i) (by norm_num)).ne'),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (Real.log_div (gaussianPDFReal_pos (m i) (v i) (x i) (hv i)).ne'
    (gaussianPDFReal_pos 0 1 (x i) (by norm_num)).ne').symm

theorem logRatio_affine (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (z : ι → ℝ) :
    logRatio m v (affine m v z) = diagonalKL m v +
      GaussianMoments.diagonalQuadratic (fun i => (v i : ℝ) - 1)
        (fun i => m i * Real.sqrt (v i : ℝ)) z := by
  rw [logRatio_eq_sum m v hv]
  simp only [affine, scalarLogRatio_affine _ _ (hv _), Finset.sum_add_distrib,
    diagonalKL, GaussianMoments.diagonalQuadratic]



/-- The actual Gaussian log-density ratio is square-integrable. -/
theorem logRatio_memLp_two (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    MemLp (logRatio m v) 2 (diagonalGaussian m v) := by
  rw [← standardGaussian_map_affine]
  apply (memLp_map_measure_iff (logRatio_measurable m v).aestronglyMeasurable
    (affine_measurable m v).aemeasurable).2
  have heq : logRatio m v ∘ affine m v = fun z => diagonalKL m v +
      GaussianMoments.diagonalQuadratic (fun i => (v i : ℝ) - 1)
        (fun i => m i * Real.sqrt (v i : ℝ)) z := by
    funext z
    exact logRatio_affine m v hv z
  rw [heq]
  exact (memLp_const _).add (GaussianMoments.diagonalQuadratic_memLp_two _ _)

/-- The exact Gaussian-to-standard-Gaussian KL integral in diagonal
coordinates, derived from the PDFs and the affine Gaussian law. -/
theorem logRatio_mean (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    (∫ x, logRatio m v x ∂diagonalGaussian m v) = diagonalKL m v := by
  rw [← standardGaussian_map_affine, integral_map
    (affine_measurable m v).aemeasurable (logRatio_measurable m v).aestronglyMeasurable]
  simp_rw [logRatio_affine m v hv]
  rw [integral_add (integrable_const _)
    ((GaussianMoments.diagonalQuadratic_memLp_two _ _).integrable (by norm_num))]
  simp [GaussianMoments.diagonalQuadratic_mean]

/-- Exact second log-density moment for a genuine Gaussian product density.
No log-density decomposition or moment identity is supplied as a hypothesis. -/
theorem logRatio_second_moment (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    (∫ x, logRatio m v x ^ 2 ∂diagonalGaussian m v) =
      diagonalKL m v ^ 2 + (1 / 2 : ℝ) * (∑ i, ((v i : ℝ) - 1) ^ 2) +
        ∑ i, m i ^ 2 * (v i : ℝ) := by
  rw [← standardGaussian_map_affine, integral_map
    (affine_measurable m v).aemeasurable
    ((logRatio_measurable m v).pow_const 2).aestronglyMeasurable]
  simp_rw [logRatio_affine m v hv]
  rw [GaussianMoments.diagonal_quadratic_second_moment]
  simp [mul_pow, Real.sq_sqrt]

end Diagonal



section Affine

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix of the reference whitening map after target unwhitening. -/
def relativeMatrix (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (B.toLinearMap.comp A.symm.toLinearMap)

def relativeOffset (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) : ι → ℝ := B (m - n)

/-- The centered quadratic coefficient is `TᵀT-I`. -/
def gramCoefficient (T : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  (∑ k, T k i * T k j) - if i = j then 1 else 0

def linearCoefficient (T : Matrix ι ι ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, T k i * b k

theorem gramCoefficient_symmetric (T : Matrix ι ι ℝ) (i j : ι) :
    gramCoefficient T i j = gramCoefficient T j i := by
  simp [gramCoefficient, mul_comm, eq_comm]

omit [DecidableEq ι] in
theorem sum_mulVec_sq (T : Matrix ι ι ℝ) (z : ι → ℝ) :
    (∑ k, (T.mulVec z k) ^ 2) =
      ∑ i, ∑ j, (∑ k, T k i * T k j) * (z i * z j) := by
  simp only [Matrix.mulVec, dotProduct, pow_two]
  calc
    (∑ k, (∑ i, T k i * z i) * (∑ j, T k j * z j)) =
        ∑ k, ∑ i, ∑ j, (T k i * z i) * (T k j * z j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ k, (T k i * z i) * (T k j * z j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

omit [DecidableEq ι] in
theorem cross_mulVec (T : Matrix ι ι ℝ) (b z : ι → ℝ) :
    (∑ k, b k * T.mulVec z k) = GaussianMoments.linear (linearCoefficient T b) z := by
  simp only [Matrix.mulVec, dotProduct, GaussianMoments.linear, linearCoefficient,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gramCoefficient_quadratic (T : Matrix ι ι ℝ) (z : ι → ℝ) :
    GaussianMoments.quadratic (gramCoefficient T) z =
      (∑ k, (T.mulVec z k) ^ 2) - ∑ i, z i ^ 2 := by
  rw [sum_mulVec_sq]
  simp only [GaussianMoments.quadratic, Fintype.sum_prod_type, gramCoefficient,
    sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp [ite_mul, ← pow_two]

/-- Expansion of an affine squared norm in the exact coefficients used for
Gaussian logarithms. -/
theorem affine_sq_difference (T : Matrix ι ι ℝ) (b z : ι → ℝ) :
    (∑ k, (b k + T.mulVec z k) ^ 2) - ∑ i, z i ^ 2 =
      (∑ k, b k ^ 2) + GaussianMoments.quadratic (gramCoefficient T) z +
        2 * GaussianMoments.linear (linearCoefficient T b) z := by
  rw [gramCoefficient_quadratic, ← cross_mulVec]
  simp only [add_sq, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  have hmul : (∑ k, 2 * b k * T.mulVec z k) = ∑ k, 2 * (b k * T.mulVec z k) := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hmul]
  ring

/-- Log ratio of two arbitrary full affine Gaussian densities. -/
def affineLogRatio (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n x : ι → ℝ) : ℝ :=
  Real.log (AffineHermite.gaussianDensity A m x / AffineHermite.gaussianDensity B n x)

omit [DecidableEq ι] in
theorem log_affineGaussianDensity (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m x : ι → ℝ) :
    Real.log (AffineHermite.gaussianDensity A m x) = Real.log (AffineHermite.jacobian A) -
      (∑ _ : ι, Real.log (2 * Real.pi) / 2) - (1 / 2 : ℝ) * ∑ i, (A (x - m) i) ^ 2 := by
  have hphi (i : ι) : 0 < HermiteGaussian.phi (A (x - m) i) :=
    gaussianPDFReal_pos 0 1 _ (by norm_num)
  have hprod : 0 < ∏ i, HermiteGaussian.phi (A (x - m) i) :=
    Finset.prod_pos (fun i _ => hphi i)
  rw [AffineHermite.gaussianDensity_formula,
    Real.log_mul (AffineHermite.jacobian_pos A).ne' hprod.ne',
    Real.log_prod (fun i _ => (hphi i).ne')]
  simp only [HermiteGaussian.phi, log_gaussianPDFReal 0 1 (by norm_num),
    NNReal.coe_one, Real.log_one, add_zero, sub_zero, mul_one,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

omit [DecidableEq ι] in
theorem affineLogRatio_formula (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n x : ι → ℝ) :
    affineLogRatio A B m n x =
      Real.log (AffineHermite.jacobian A) - Real.log (AffineHermite.jacobian B) +
        (1 / 2 : ℝ) * ((∑ i, (B (x - n) i) ^ 2) - ∑ i, (A (x - m) i) ^ 2) := by
  unfold affineLogRatio
  rw [Real.log_div (AffineHermite.gaussianDensity_pos A m x).ne'
    (AffineHermite.gaussianDensity_pos B n x).ne',
    log_affineGaussianDensity, log_affineGaussianDensity]
  ring

omit [DecidableEq ι] in
theorem whitening_symm_apply (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m z : ι → ℝ) :
    (AffineHermite.whitening A m).symm z = A.symm z + m := by
  apply (AffineHermite.whitening A m).injective
  rw [MeasurableEquiv.apply_symm_apply, AffineHermite.whitening_apply]
  simp

/-- Exact first-moment expression in arbitrary relative whitening coordinates. -/
def affineKL (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) : ℝ :=
  Real.log (AffineHermite.jacobian A) - Real.log (AffineHermite.jacobian B) +
    (1 / 2 : ℝ) * ((∑ i, gramCoefficient (relativeMatrix A B) i i) +
      ∑ i, relativeOffset B m n i ^ 2)

/-- The true density ratio of two arbitrary affine Gaussians becomes the
proved Gaussian quadratic polynomial under target whitening. -/
theorem affineLogRatio_whitening_symm
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n z : ι → ℝ) :
    affineLogRatio A B m n ((AffineHermite.whitening A m).symm z) =
      GaussianMoments.quadraticLog (affineKL A B m n)
        (gramCoefficient (relativeMatrix A B))
        (linearCoefficient (relativeMatrix A B) (relativeOffset B m n)) z := by
  rw [affineLogRatio_formula, whitening_symm_apply]
  have hA : A (A.symm z + m - m) = z := by simp
  have hB : B (A.symm z + m - n) =
      relativeOffset B m n + (relativeMatrix A B).mulVec z := by
    rw [show A.symm z + m - n = (m - n) + A.symm z by abel, map_add]
    simp [relativeOffset, relativeMatrix]
  rw [hA, hB]
  simp only [Pi.add_apply]
  rw [affine_sq_difference]
  unfold GaussianMoments.quadraticLog GaussianMoments.centeredQuadratic affineKL
  ring



omit [DecidableEq ι] in
/-- Identification of the product Gaussian law with the actual tensor
standard Gaussian density used by the Hermite development. -/
theorem standardGaussian_eq_withDensity :
    GaussianMoments.standardGaussian (ι := ι) = (volume : Measure (ι → ℝ)).withDensity
      (fun x => ENNReal.ofReal (TensorHermite.standardDensity x)) := by
  simpa only [GaussianMoments.standardGaussian, diagonalGaussian, diagonalPDF,
    TensorHermite.standardDensity, HermiteGaussian.phi] using
    diagonalGaussian_eq_withDensity (fun _ : ι => 0) (fun _ => 1) (by simp)

omit [DecidableEq ι] in
theorem standardGaussian_integral_eq_weighted (f : (ι → ℝ) → ℝ) :
    (∫ z, f z ∂GaussianMoments.standardGaussian) =
      ∫ z, TensorHermite.standardDensity z * f z := by
  rw [standardGaussian_eq_withDensity]
  have hm : Measurable (fun x : ι → ℝ => ENNReal.ofReal (TensorHermite.standardDensity x)) := by
    change Measurable (fun x => ENNReal.ofReal (diagonalPDF (fun _ => 0) (fun _ => 1) x))
    exact (diagonalPDF_measurable _ _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp) f]
  simp only [ENNReal.toReal_ofReal (TensorHermite.standardDensity.nonneg _), smul_eq_mul]

omit [DecidableEq ι] in
theorem standardGaussian_integrable_iff_weighted (f : (ι → ℝ) → ℝ) :
    Integrable f GaussianMoments.standardGaussian ↔
      Integrable (fun z => TensorHermite.standardDensity z * f z) volume := by
  rw [standardGaussian_eq_withDensity]
  have hm : Measurable (fun x : ι → ℝ => ENNReal.ofReal (TensorHermite.standardDensity x)) := by
    change Measurable (fun x => ENNReal.ofReal (diagonalPDF (fun _ => 0) (fun _ => 1) x))
    exact (diagonalPDF_measurable _ _).ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hm (by simp)]
  simp only [ENNReal.toReal_ofReal (TensorHermite.standardDensity.nonneg _), smul_eq_mul]

omit [DecidableEq ι] in
/-- Change of variables for expectations under an arbitrary nondegenerate
Gaussian density, with its whitening map supplied as an actual equivalence. -/
theorem affineGaussian_integral (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ)
    (f : (ι → ℝ) → ℝ) :
    (∫ x, AffineHermite.gaussianDensity A m x * f x) =
      ∫ z, f ((AffineHermite.whitening A m).symm z) ∂GaussianMoments.standardGaussian := by
  rw [standardGaussian_integral_eq_weighted]
  have h := AffineHermite.integral_scaled_pullback (AffineHermite.whitening A m)
    (AffineHermite.jacobian A) (AffineHermite.jacobian_pos A) (AffineHermite.map_whitening A m)
    (fun z => TensorHermite.standardDensity z * f ((AffineHermite.whitening A m).symm z))
  simpa only [AffineHermite.gaussianDensity, AffineHermite.densityPullback,
    MeasurableEquiv.symm_apply_apply, mul_assoc] using h

omit [DecidableEq ι] in
theorem affineGaussian_integrable (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ)
    (f : (ι → ℝ) → ℝ)
    (hf : Integrable (fun z => f ((AffineHermite.whitening A m).symm z))
      GaussianMoments.standardGaussian) :
    Integrable (fun x => AffineHermite.gaussianDensity A m x * f x) volume := by
  have hw := (standardGaussian_integrable_iff_weighted _).mp hf
  have h := AffineHermite.integrable_scaled_pullback (AffineHermite.whitening A m)
    (AffineHermite.jacobian A) (AffineHermite.map_whitening A m) hw
  simpa only [AffineHermite.gaussianDensity, AffineHermite.densityPullback,
    MeasurableEquiv.symm_apply_apply, mul_assoc] using h

theorem affineLogRatio_reparam_memLp_two
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    MemLp (fun z => affineLogRatio A B m n ((AffineHermite.whitening A m).symm z))
      2 GaussianMoments.standardGaussian := by
  simp_rw [affineLogRatio_whitening_symm]
  exact GaussianMoments.quadraticLog_memLp_two _ _ _

/-- First log moment is genuinely integrable for every pair of these full
Gaussian densities; no covariance-conditioning assumption is needed. -/
theorem affineLogRatio_integrable
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    Integrable (fun x => AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x)
      volume := by
  apply affineGaussian_integrable
  exact (affineLogRatio_reparam_memLp_two A B m n).integrable (by norm_num)

/-- The squared log moment is genuinely integrable for every pair of these
full Gaussian densities. -/
theorem affineLogRatio_sq_integrable
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    Integrable (fun x => AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x ^ 2)
      volume := by
  apply affineGaussian_integrable
  exact (affineLogRatio_reparam_memLp_two A B m n).integrable_sq

/-- Exact KL integral for arbitrary full affine Gaussian densities. -/
theorem affineLogRatio_mean
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    (∫ x, AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x) =
      affineKL A B m n := by
  rw [affineGaussian_integral]
  simp_rw [affineLogRatio_whitening_symm]
  exact GaussianMoments.quadraticLog_mean _ _ _

/-- The exact squared log-density moment for arbitrary full Gaussians.

Here `T = B A⁻¹`, `b = B(m-n)`, `C = TᵀT-I`, and `η = Tᵀb`.
Both the log-density decomposition and the Gaussian moments used in this
formula are proved above, and all displayed real integrals are integrable. -/
theorem affineLogRatio_second_moment
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    (∫ x, AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x ^ 2) =
      affineKL A B m n ^ 2 +
        (1 / 2 : ℝ) * (∑ i, ∑ j, gramCoefficient (relativeMatrix A B) i j ^ 2) +
          ∑ i, linearCoefficient (relativeMatrix A B) (relativeOffset B m n) i ^ 2 := by
  rw [affineGaussian_integral]
  simp_rw [affineLogRatio_whitening_symm]
  exact GaussianMoments.quadraticLog_second_moment _ _ _
    (gramCoefficient_symmetric (relativeMatrix A B))



/-- Covariance of the target after the reference's whitening transform. -/
def relativeCovariance (T : Matrix ι ι ℝ) : Matrix ι ι ℝ := T * T.transpose

omit [DecidableEq ι] in
theorem relativeCovariance_apply (T : Matrix ι ι ℝ) (i j : ι) :
    relativeCovariance T i j = ∑ k, T i k * T j k := by
  simp [relativeCovariance, Matrix.mul_apply]

theorem gramCoefficient_trace (T : Matrix ι ι ℝ) :
    (∑ i, gramCoefficient T i i) =
      (∑ i, relativeCovariance T i i) - (Fintype.card ι : ℝ) := by
  simp only [gramCoefficient, ite_true, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, relativeCovariance_apply]
  congr 1
  exact Finset.sum_comm

theorem matrix_deviation_sq (M : Matrix ι ι ℝ) :
    (∑ i, ∑ j, (M i j - if i = j then 1 else 0) ^ 2) =
      (∑ i, ∑ j, M i j ^ 2) - 2 * (∑ i, M i i) + (Fintype.card ι : ℝ) := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [mul_ite, ite_pow, Finset.mul_sum]

omit [DecidableEq ι] in
/-- Equality of the squared Frobenius norms of `TᵀT` and `TTᵀ`, proved by
finite-sum rearrangement. -/
theorem gram_sq_sum_eq_covariance_sq_sum (T : Matrix ι ι ℝ) :
    (∑ i, ∑ j, (∑ k, T k i * T k j) ^ 2) =
      ∑ k, ∑ l, (relativeCovariance T k l) ^ 2 := by
  simp only [relativeCovariance_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, (T l i * T l j) * (T k i * T k j)) =
        ∑ k, ∑ l, ∑ i, ∑ j, (T l i * T l j) * (T k i * T k j) := by
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Equality of the relative-covariance Frobenius error in the target and
reference whitened coordinate systems. -/
theorem gramCoefficient_frobenius (T : Matrix ι ι ℝ) :
    (∑ i, ∑ j, gramCoefficient T i j ^ 2) =
      ∑ i, ∑ j, (relativeCovariance T i j - if i = j then 1 else 0) ^ 2 := by
  unfold gramCoefficient
  rw [matrix_deviation_sq (fun i j => ∑ k, T k i * T k j),
    matrix_deviation_sq (relativeCovariance T), gram_sq_sum_eq_covariance_sq_sum]
  have ht : (∑ i, ∑ k, T k i * T k i) = ∑ i, relativeCovariance T i i := by
    simp only [relativeCovariance_apply]
    exact Finset.sum_comm
  rw [ht]

omit [DecidableEq ι] in
/-- The linear Gaussian contribution is the relative covariance quadratic
form in the whitened displacement. -/
theorem linearCoefficient_sq_sum (T : Matrix ι ι ℝ) (b : ι → ℝ) :
    (∑ i, linearCoefficient T b i ^ 2) =
      ∑ i, ∑ j, b i * relativeCovariance T i j * b j := by
  change (∑ i, (T.transpose.mulVec b i) ^ 2) = _
  rw [sum_mulVec_sq]
  simp only [Matrix.transpose_apply, relativeCovariance_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem relativeCovariance_det (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    (relativeCovariance (relativeMatrix A B)).det =
      (LinearMap.det B.toLinearMap / LinearMap.det A.toLinearMap) ^ 2 := by
  rw [relativeCovariance, Matrix.det_mul, Matrix.det_transpose, ← pow_two,
    relativeMatrix, LinearMap.det_toMatrix', LinearMap.det_comp, LinearEquiv.det_coe_symm]
  rfl

theorem log_relativeCovariance_det (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    Real.log (relativeCovariance (relativeMatrix A B)).det =
      2 * (Real.log (AffineHermite.jacobian B) - Real.log (AffineHermite.jacobian A)) := by
  rw [relativeCovariance_det, Real.log_pow,
    Real.log_div B.isUnit_det'.ne_zero A.isUnit_det'.ne_zero]
  simp [AffineHermite.jacobian, Real.log_abs]

/-- The usual trace/log-determinant KL formula, derived for the actual
arbitrary-affine Gaussian density pair. -/
theorem affineKL_covariance_formula
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    affineKL A B m n = (1 / 2 : ℝ) *
      ((∑ i, relativeCovariance (relativeMatrix A B) i i) - (Fintype.card ι : ℝ) -
        Real.log (relativeCovariance (relativeMatrix A B)).det +
          ∑ i, relativeOffset B m n i ^ 2) := by
  unfold affineKL
  rw [gramCoefficient_trace, log_relativeCovariance_det]
  ring

/-- The manuscript's exact second log-moment identity in relative covariance
coordinates: KL² + one-half Frobenius covariance error + bᵀ R b. -/
theorem affineLogRatio_second_moment_covariance
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    (∫ x, AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x ^ 2) =
      affineKL A B m n ^ 2 +
        (1 / 2 : ℝ) * (∑ i, ∑ j,
          (relativeCovariance (relativeMatrix A B) i j - if i = j then 1 else 0) ^ 2) +
        ∑ i, ∑ j, relativeOffset B m n i * relativeCovariance (relativeMatrix A B) i j *
          relativeOffset B m n j := by
  rw [affineLogRatio_second_moment, gramCoefficient_frobenius, linearCoefficient_sq_sum]

end Affine

end GMM.RelativeGaussian

end

/-! ## RelativeBounds -/
/-!
# Relative-covariance bounds for actual Gaussian log-density moments

This file connects the full affine Gaussian integral identities to the
covariance eigenvalues, Frobenius error, and whitened mean displacement.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators

namespace GMM.RelativeBounds

open RelativeGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem relativeCovariance_posSemidef (T : Matrix ι ι ℝ) :
    (relativeCovariance T).PosSemidef := by
  simpa only [relativeCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose T

/-- Relative covariance is strictly positive definite because both whitening
maps are invertible. -/
theorem relativeCovariance_posDef (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    (relativeCovariance (relativeMatrix A B)).PosDef := by
  apply (relativeCovariance_posSemidef _).posDef_iff_det_ne_zero.mpr
  rw [relativeCovariance_det]
  exact pow_ne_zero 2 (div_ne_zero B.isUnit_det'.ne_zero A.isUnit_det'.ne_zero)

/-- The genuine eigenvalues of the relative covariance `B A⁻¹ (B A⁻¹)ᵀ`. -/
def eigenvalues (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : ι → ℝ :=
  (relativeCovariance_posDef A B).isHermitian.eigenvalues

theorem eigenvalues_pos (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (i : ι) :
    0 < eigenvalues A B i := (relativeCovariance_posDef A B).eigenvalues_pos i

omit [DecidableEq ι] in
/-- Squared Frobenius norm is trace of the square for a real symmetric matrix. -/
theorem sum_sq_eq_trace_sq (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    (∑ i, ∑ j, M i j ^ 2) = (M * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hs : M j i = M i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hM.eq i) j
  rw [hs, pow_two]

/-- The spectral theorem gives the trace of a square as the sum of squared
eigenvalues; it is not assumed as a Frobenius-invariance premise. -/
theorem trace_sq_eq_sum_eigenvalues_sq (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    (M * M).trace = ∑ i, hM.eigenvalues i ^ 2 := by
  let D := Matrix.diagonal (fun i => hM.eigenvalues i)
  let F := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.eigenvectorUnitary
  have hdiag : M = F D := by simpa only [D, F, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hM.spectral_theorem
  calc
    (M * M).trace = (F (D * D)).trace := by rw [map_mul, ← hdiag]
    _ = (D * D).trace := by
      dsimp only [F]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
        Unitary.coe_star_mul_self, Matrix.one_mul]
    _ = ∑ i, hM.eigenvalues i ^ 2 := by
      simp [D, Matrix.diagonal_mul_diagonal, pow_two]

/-- The actual Frobenius error from identity equals the spectral square error. -/
theorem frobenius_deviation_eq_eigenvalue_deviation (M : Matrix ι ι ℝ)
    (hM : M.IsHermitian) :
    (∑ i, ∑ j, (M i j - if i = j then 1 else 0) ^ 2) =
      ∑ i, (hM.eigenvalues i - 1) ^ 2 := by
  rw [matrix_deviation_sq, sum_sq_eq_trace_sq M hM, trace_sq_eq_sum_eigenvalues_sq M hM]
  have ht : (∑ i, M i i) = ∑ i, hM.eigenvalues i := hM.trace_eq_sum_eigenvalues
  rw [ht]
  simp [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Trace minus dimension minus log determinant, expressed through the true
positive eigenvalues of an SPD matrix. -/
theorem trace_logdet_eq_sum (M : Matrix ι ι ℝ) (hM : M.PosDef) :
    (∑ i, M i i) - (Fintype.card ι : ℝ) - Real.log M.det =
      ∑ i, (hM.isHermitian.eigenvalues i - 1 - Real.log (hM.isHermitian.eigenvalues i)) := by
  have ht : (∑ i, M i i) = ∑ i, hM.isHermitian.eigenvalues i := hM.isHermitian.trace_eq_sum_eigenvalues
  rw [ht, hM.isHermitian.det_eq_prod_eigenvalues, Real.log_prod]
  · simp [Finset.sum_sub_distrib]
  · intro i _
    exact (hM.eigenvalues_pos i).ne'

/-- The actual KL integral's coefficient equals the standard spectral formula. -/
theorem affineKL_spectral_formula
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    affineKL A B m n = (1 / 2 : ℝ) *
      ((∑ i, (eigenvalues A B i - 1 - Real.log (eigenvalues A B i))) +
        ∑ i, relativeOffset B m n i ^ 2) := by
  rw [affineKL_covariance_formula, trace_logdet_eq_sum _ (relativeCovariance_posDef A B)]
  rfl

theorem affineKL_nonneg (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    0 ≤ affineKL A B m n := by
  rw [affineKL_spectral_formula]
  apply mul_nonneg (by norm_num)
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ => by
      have h := Real.log_le_sub_one_of_pos (eigenvalues_pos A B i)
      linarith
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Squared Frobenius covariance error. -/
def covarianceErrorSq (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : ℝ :=
  ∑ i, ∑ j, (relativeCovariance (relativeMatrix A B) i j - if i = j then 1 else 0) ^ 2

/-- Squared whitened mean displacement. -/
def displacementSq (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) : ℝ :=
  ∑ i, relativeOffset B m n i ^ 2

theorem covarianceErrorSq_spectral (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    covarianceErrorSq A B = ∑ i, (eigenvalues A B i - 1) ^ 2 :=
  frobenius_deviation_eq_eigenvalue_deviation _ (relativeCovariance_posDef A B).isHermitian

/-- The spectral lower bound gives an actual Gaussian KL bound in covariance
and displacement coordinates. -/
theorem affineKL_le (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (K : ℝ)
    (hlower : ∀ i, (eigenvalues A B i)⁻¹ ≤ K) :
    affineKL A B m n ≤ K / 2 * covarianceErrorSq A B + displacementSq B m n / 2 := by
  rw [affineKL_spectral_formula, covarianceErrorSq_spectral]
  have hs : (∑ i, (eigenvalues A B i - 1 - Real.log (eigenvalues A B i))) ≤
      K * ∑ i, (eigenvalues A B i - 1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Parameters.covariance_log_bound (eigenvalues_pos A B i) (hlower i)
  dsimp [displacementSq]
  linarith

/-- A spectral upper bound produces the actual Loewner upper bound. -/
theorem spectral_upper_posSemidef (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (K : ℝ)
    (hupper : ∀ i, hM.eigenvalues i ≤ K) : (K • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
  let D := Matrix.diagonal (fun i => hM.eigenvalues i)
  let F := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.eigenvectorUnitary
  have hdiag : M = F D := by
    simpa only [D, F, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hM.spectral_theorem
  have he : K • (1 : Matrix ι ι ℝ) - M =
      F (Matrix.diagonal (fun i => K - hM.eigenvalues i)) := by
    calc
      _ = F (K • (1 : Matrix ι ι ℝ)) - F D := by rw [map_smul, map_one, ← hdiag]
      _ = F (K • (1 : Matrix ι ι ℝ) - D) := (map_sub _ _ _).symm
      _ = _ := by
        congr 1
        rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  rw [he]
  dsimp only [F]
  rw [Unitary.conjStarAlgAut_apply]
  have hD : (Matrix.diagonal (fun i => K - hM.eigenvalues i)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hupper i))
  simpa only [Matrix.star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same (hM.eigenvectorUnitary : Matrix ι ι ℝ)

/-- The upper relative-eigenvalue bound controls the actual displacement
quadratic form by `K` times the squared Euclidean displacement. -/
theorem quadratic_le_of_eigenvalues_le (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    (K : ℝ) (hupper : ∀ i, hM.eigenvalues i ≤ K) (b : ι → ℝ) :
    (∑ i, ∑ j, b i * M i j * b j) ≤ K * ∑ i, b i ^ 2 := by
  have hp := (spectral_upper_posSemidef M hM K hupper).dotProduct_mulVec_nonneg b
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp
  have he : b ⬝ᵥ M.mulVec b = ∑ i, ∑ j, b i * M i j * b j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hp
  have hb : b ⬝ᵥ b = ∑ i, b i ^ 2 := by simp only [dotProduct, pow_two]
  rw [hb] at hp
  linarith

/-- The actual squared Gaussian log-ratio is bounded using only the relative
lower and upper eigenvalue bounds and the two squared errors. -/
theorem affineLogRatio_second_moment_le
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (K : ℝ)
    (hlower : ∀ i, (eigenvalues A B i)⁻¹ ≤ K)
    (hupper : ∀ i, eigenvalues A B i ≤ K) :
    (∫ x, AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x ^ 2) ≤
      (K * covarianceErrorSq A B + displacementSq B m n) ^ 2 / 4 +
        covarianceErrorSq A B / 2 + K * displacementSq B m n := by
  have hl := affineKL_le A B m n K hlower
  have hn := affineKL_nonneg A B m n
  have hsq := (sq_le_sq₀ hn (hn.trans hl)).mpr hl
  have hu := quadratic_le_of_eigenvalues_le
    (relativeCovariance (relativeMatrix A B)) (relativeCovariance_posDef A B).isHermitian K
    hupper (relativeOffset B m n)
  rw [affineLogRatio_second_moment_covariance]
  change _ ≤ _ at hu
  change affineKL A B m n ^ 2 + (1 / 2 : ℝ) * covarianceErrorSq A B + _ ≤ _
  change _ ≤ K * displacementSq B m n at hu
  nlinarith

theorem covarianceErrorSq_nonneg (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    0 ≤ covarianceErrorSq A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
theorem displacementSq_nonneg (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    0 ≤ displacementSq B m n := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- If `Δ ≥ 1` bounds `K`, the Frobenius error, and the whitened displacement,
the second log moment is at most `(5/2) Δ⁶`. The corresponding L² norm is
therefore of order `Δ³`, with an explicit universal constant. -/
theorem affineLogRatio_second_moment_le_delta
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (K Δ : ℝ)
    (hK : 0 ≤ K) (hΔ : 1 ≤ Δ) (hKΔ : K ≤ Δ)
    (hF : covarianceErrorSq A B ≤ Δ ^ 2) (hU : displacementSq B m n ≤ Δ ^ 2)
    (hlower : ∀ i, (eigenvalues A B i)⁻¹ ≤ K)
    (hupper : ∀ i, eigenvalues A B i ≤ K) :
    (∫ x, AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x ^ 2) ≤
      (5 / 2 : ℝ) * Δ ^ 6 := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have hF0 := covarianceErrorSq_nonneg A B
  have hU0 := displacementSq_nonneg B m n
  have h23 : Δ ^ 2 ≤ Δ ^ 3 := pow_le_pow_right₀ hΔ (by decide)
  have h26 : Δ ^ 2 ≤ Δ ^ 6 := pow_le_pow_right₀ hΔ (by decide)
  have h36 : Δ ^ 3 ≤ Δ ^ 6 := pow_le_pow_right₀ hΔ (by decide)
  have hKF : K * covarianceErrorSq A B ≤ Δ ^ 3 := by
    calc
      _ ≤ Δ * Δ ^ 2 := mul_le_mul hKΔ hF hF0 hΔ0
      _ = _ := by ring
  have hKU : K * displacementSq B m n ≤ Δ ^ 3 := by
    calc
      _ ≤ Δ * Δ ^ 2 := mul_le_mul hKΔ hU hU0 hΔ0
      _ = _ := by ring
  have hsum : K * covarianceErrorSq A B + displacementSq B m n ≤ 2 * Δ ^ 3 := by
    linarith
  have hsq := (sq_le_sq₀ (add_nonneg (mul_nonneg hK hF0) hU0)
    (by positivity : 0 ≤ 2 * Δ ^ 3)).mpr hsum
  have hfirst : (K * covarianceErrorSq A B + displacementSq B m n) ^ 2 / 4 ≤ Δ ^ 6 := by
    nlinarith
  have h := affineLogRatio_second_moment_le A B m n K hlower hupper
  linarith

/-- An explicit `Δ³` bound on the actual relative Gaussian L² log moment. -/
theorem affineLogRatio_L2_le_delta
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (K Δ : ℝ)
    (hK : 0 ≤ K) (hΔ : 1 ≤ Δ) (hKΔ : K ≤ Δ)
    (hF : covarianceErrorSq A B ≤ Δ ^ 2) (hU : displacementSq B m n ≤ Δ ^ 2)
    (hlower : ∀ i, (eigenvalues A B i)⁻¹ ≤ K)
    (hupper : ∀ i, eigenvalues A B i ≤ K) :
    Real.sqrt (∫ x, AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x ^ 2) ≤
      Real.sqrt (5 / 2 : ℝ) * Δ ^ 3 := by
  have h := Real.sqrt_le_sqrt
    (affineLogRatio_second_moment_le_delta A B m n K Δ hK hΔ hKΔ hF hU hlower hupper)
  have he : Real.sqrt ((5 / 2 : ℝ) * Δ ^ 6) = Real.sqrt (5 / 2 : ℝ) * Δ ^ 3 := by
    rw [Real.sqrt_mul (by norm_num)]
    have hp : Δ ^ 6 = (Δ ^ 3) ^ 2 := by ring
    rw [hp, Real.sqrt_sq (by positivity : 0 ≤ Δ ^ 3)]
  exact h.trans_eq he

end GMM.RelativeBounds

end

/-! ## HermiteParameters -/
noncomputable section

open scoped BigOperators

namespace GMM.HermiteParameters

def rho (K : ℝ) : ℝ := 1 + 1 / (2 * K)
def tilt (K : ℝ) : ℝ := (rho K ^ 2 - 1) / 4
def covarianceEnergy (θ : ℝ) : ℝ := (θ - 1) ^ 2 / θ
def meanDenominator (K θ : ℝ) : ℝ := 2 - (rho K - 1) * (θ - 1)

theorem rho_gt_one {K : ℝ} (hK : 1 ≤ K) : 1 < rho K := by
  dsimp [rho]
  have : 0 < 1 / (2 * K) := by positivity
  linarith

theorem tilt_nonneg {K : ℝ} (hK : 1 ≤ K) : 0 ≤ tilt K := by
  have h := rho_gt_one hK
  dsimp [tilt]
  nlinarith

theorem tilt_le {K : ℝ} (hK : 1 ≤ K) : tilt K ≤ 5 / (16 * K) := by
  have hK0 : 0 < K := by linarith
  dsimp [tilt, rho]
  apply (le_of_mul_le_mul_left (a := 16 * K ^ 2) ?_ (by positivity))
  field_simp
  nlinarith

/-- The relative eigenvalue bound controls (θ−1)²/θ without a factor d. -/
theorem covarianceEnergy_le {K θ : ℝ} (hθ : 0 < θ)
    (hlower : θ⁻¹ ≤ K) (hupper : θ ≤ K) : covarianceEnergy θ ≤ K := by
  by_cases h : 1 ≤ θ
  · calc
      covarianceEnergy θ ≤ θ := by
        dsimp [covarianceEnergy]
        apply (div_le_iff₀ hθ).2
        nlinarith
      _ ≤ K := hupper
  · have hle : θ ≤ 1 := le_of_lt (lt_of_not_ge h)
    calc
      covarianceEnergy θ ≤ θ⁻¹ := by
        dsimp [covarianceEnergy]
        rw [inv_eq_one_div]
        apply (div_le_div_iff_of_pos_right hθ).2
        nlinarith
      _ ≤ K := hlower

theorem tilted_covariance_le {K θ : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ)
    (hlower : θ⁻¹ ≤ K) (hupper : θ ≤ K) :
    tilt K * covarianceEnergy θ ≤ 5 / 16 := by
  have hK0 : 0 < K := by linarith
  have h := mul_le_mul_of_nonneg_right (tilt_le hK) hK0.le
  have heq : 5 / (16 * K) * K = (5 / 16 : ℝ) := by field_simp
  rw [heq] at h
  exact (mul_le_mul_of_nonneg_left (covarianceEnergy_le hθ hlower hupper)
    (tilt_nonneg hK)).trans h

theorem half_neg_log_one_sub_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    -(1 / 2 : ℝ) * Real.log (1 - z) ≤ z := by
  have hp : 0 < 1 - z := by linarith
  have hi : (1 - z)⁻¹ ≤ 1 + 2 * z := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]
  have hl := Real.one_sub_inv_le_log_of_pos hp
  linarith

/-- The exact 5/16 covariance constant in the weighted-energy estimate. -/
theorem covariance_log_factor_le {K θ : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ)
    (hlower : θ⁻¹ ≤ K) (hupper : θ ≤ K) :
    -(1 / 2 : ℝ) * Real.log (1 - tilt K * covarianceEnergy θ) ≤
      (5 / 16 : ℝ) * (θ - 1) ^ 2 := by
  have hK0 : 0 < K := by linarith
  have he : 0 ≤ covarianceEnergy θ := div_nonneg (sq_nonneg _) hθ.le
  have hz := tilted_covariance_le hK hθ hlower hupper
  have hlog := half_neg_log_one_sub_le (mul_nonneg (tilt_nonneg hK) he)
    (show tilt K * covarianceEnergy θ ≤ 1 / 2 by linarith)
  have hprod : tilt K * θ⁻¹ ≤ 5 / 16 := by
    calc
      tilt K * θ⁻¹ ≤ tilt K * K :=
        mul_le_mul_of_nonneg_left hlower (tilt_nonneg hK)
      _ ≤ 5 / (16 * K) * K := mul_le_mul_of_nonneg_right (tilt_le hK) hK0.le
      _ = 5 / 16 := by field_simp
  calc
    -(1 / 2 : ℝ) * Real.log (1 - tilt K * covarianceEnergy θ) ≤
        tilt K * covarianceEnergy θ := hlog
    _ = (tilt K * θ⁻¹) * (θ - 1) ^ 2 := by dsimp [covarianceEnergy]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)

theorem meanDenominator_ge {K θ : ℝ} (hK : 1 ≤ K) (hupper : θ ≤ K) :
    (3 / 2 : ℝ) ≤ meanDenominator K θ := by
  have hK0 : 0 < K := by linarith
  dsimp [meanDenominator, rho]
  apply (le_of_mul_le_mul_left (a := 2 * K) ?_ (by positivity))
  field_simp
  nlinarith

/-- The exact 1/(6K) coefficient of the squared relative mean. -/
theorem mean_factor_le {K θ u : ℝ} (hK : 1 ≤ K) (hupper : θ ≤ K) :
    (rho K - 1) / 2 * (u ^ 2 / meanDenominator K θ) ≤ u ^ 2 / (6 * K) := by
  have hK0 : 0 < K := by linarith
  have hd := meanDenominator_ge hK hupper
  have hd0 : 0 < meanDenominator K θ := by linarith
  have ht : (rho K - 1) / 2 = 1 / (4 * K) := by dsimp [rho]; ring
  rw [ht]
  apply (le_of_mul_le_mul_left (a := 12 * K * meanDenominator K θ) ?_ (by positivity))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg u)]

theorem log_rho_lower_bound {K : ℝ} (hK : 1 ≤ K) :
    1 / (3 * K) ≤ Real.log (rho K) := by
  have hK0 : 0 < K := by linarith
  have hr := rho_gt_one hK
  have hl := Real.one_sub_inv_le_log_of_pos (show 0 < rho K by linarith)
  have hi : 1 / (3 * K) ≤ 1 - (rho K)⁻¹ := by
    dsimp [rho]
    apply (le_of_mul_le_mul_left (a := 3 * K * (2 * K + 1)) ?_ (by positivity))
    field_simp
    nlinarith
  exact hi.trans hl

/-- Logarithm of the normalized weighted Hermite energy in diagonal
relative coordinates. Its equality to the analytic coefficient energy is
a separate theorem; this definition contains no approximation assumption. -/
def logWeightedEnergy {ι : Type*} [Fintype ι] (K : ℝ) (θ u : ι → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i, Real.log (1 - tilt K * covarianceEnergy (θ i))) +
    (rho K - 1) / 2 * (∑ i, u i ^ 2 / meanDenominator K (θ i))

theorem logWeightedEnergy_le {ι : Type*} [Fintype ι] {K : ℝ} (θ u : ι → ℝ)
    (hK : 1 ≤ K) (hθ : ∀ i, 0 < θ i)
    (hlower : ∀ i, (θ i)⁻¹ ≤ K) (hupper : ∀ i, θ i ≤ K) :
    logWeightedEnergy K θ u ≤
      (5 / 16 : ℝ) * (∑ i, (θ i - 1) ^ 2) + (∑ i, u i ^ 2) / (6 * K) := by
  dsimp [logWeightedEnergy]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  apply add_le_add
  · exact Finset.sum_le_sum fun i _ => covariance_log_factor_le hK (hθ i) (hlower i) (hupper i)
  · exact Finset.sum_le_sum fun i _ => mean_factor_le hK (hupper i)

theorem weighted_tail_exponential_bound {ι : Type*} [Fintype ι] {K : ℝ}
    (θ u : ι → ℝ) (D : ℕ) (hK : 1 ≤ K) (hθ : ∀ i, 0 < θ i)
    (hlower : ∀ i, (θ i)⁻¹ ≤ K) (hupper : ∀ i, θ i ≤ K) :
    Real.exp (logWeightedEnergy K θ u - ((D : ℝ) + 1) * Real.log (rho K)) ≤
      Real.exp ((5 / 16 : ℝ) * (∑ i, (θ i - 1) ^ 2) +
        (∑ i, u i ^ 2) / (6 * K) - ((D : ℝ) + 1) / (3 * K)) := by
  apply Real.exp_le_exp.mpr
  have he := logWeightedEnergy_le θ u hK hθ hlower hupper
  have hl := mul_le_mul_of_nonneg_left (log_rho_lower_bound hK)
    (show 0 ≤ (D : ℝ) + 1 by positivity)
  simp only [mul_one_div] at hl
  linarith

end GMM.HermiteParameters

end

/-! ## GaussianEnergy -/
noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GMM.GaussianEnergy

theorem log_pdf (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) =
      -(Real.log (2 * Real.pi) + Real.log (v : ℝ)) / 2 -
        (x - m) ^ 2 / (2 * v) := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  unfold gaussianPDFReal
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv,
    Real.log_exp, Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hvpos.ne']
  ring

def squareVariance (v : ℝ≥0) (hv2 : (v : ℝ) < 2) : ℝ≥0 :=
  ⟨(v : ℝ) / (2 - v), div_nonneg v.coe_nonneg (by linarith)⟩

@[simp] theorem coe_squareVariance (v : ℝ≥0) (hv2 : (v : ℝ) < 2) :
    (squareVariance v hv2 : ℝ) = (v : ℝ) / (2 - v) := rfl

theorem squareVariance_ne_zero (v : ℝ≥0) (hv : v ≠ 0) (hv2 : (v : ℝ) < 2) :
    squareVariance v hv2 ≠ 0 := by
  apply NNReal.coe_ne_zero.mp
  exact div_ne_zero (NNReal.coe_ne_zero.mpr hv) (by linarith)

def logSquareFactor (m : ℝ) (v : ℝ≥0) : ℝ :=
  -(1 / 2 : ℝ) * Real.log ((v : ℝ) * (2 - v)) + m ^ 2 / (2 - v)

/-- Completing the square for g²/φ, including its exact normalizing constant. -/
theorem square_pdf_ratio (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hv2 : (v : ℝ) < 2) (x : ℝ) :
    gaussianPDFReal m v x ^ 2 / gaussianPDFReal 0 1 x =
      Real.exp (logSquareFactor m v) *
        gaussianPDFReal (2 * m / (2 - v)) (squareVariance v hv2) x := by
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hd : 0 < 2 - (v : ℝ) := by linarith
  have hw := squareVariance_ne_zero v hv hv2
  have hg := gaussianPDFReal_pos m v x hv
  have hφ := gaussianPDFReal_pos 0 1 x (by simp)
  have hgp := gaussianPDFReal_pos (2 * m / (2 - v)) (squareVariance v hv2) x hw
  apply Real.log_injOn_pos (div_pos (sq_pos_of_pos hg) hφ)
    (mul_pos (Real.exp_pos _) hgp)
  rw [Real.log_div (pow_ne_zero 2 hg.ne') hφ.ne', Real.log_pow,
    Real.log_mul (Real.exp_ne_zero _) hgp.ne', Real.log_exp,
    log_pdf m v hv x, log_pdf 0 1 (by simp) x,
    log_pdf _ _ hw x]
  simp only [NNReal.coe_one, Real.log_one, add_zero, sub_zero, mul_one]
  simp only [logSquareFactor, coe_squareVariance]
  rw [Real.log_mul hv0.ne' hd.ne', Real.log_div hv0.ne' hd.ne']
  field_simp
  ring

theorem square_pdf_ratio_integrable (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hv2 : (v : ℝ) < 2) :
    Integrable (fun x => gaussianPDFReal m v x ^ 2 / gaussianPDFReal 0 1 x) := by
  simp_rw [square_pdf_ratio m v hv hv2]
  exact (integrable_gaussianPDFReal _ _).const_mul _

/-- The actual scalar Gaussian squared-density integral. -/
theorem integral_square_pdf_ratio (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hv2 : (v : ℝ) < 2) :
    (∫ x, gaussianPDFReal m v x ^ 2 / gaussianPDFReal 0 1 x) =
      Real.exp (logSquareFactor m v) := by
  simp_rw [square_pdf_ratio m v hv hv2]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (squareVariance_ne_zero v hv hv2),
    mul_one]

theorem exp_logSquareFactor (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hv2 : (v : ℝ) < 2) :
    Real.exp (logSquareFactor m v) =
      (Real.sqrt ((v : ℝ) * (2 - v)))⁻¹ * Real.exp (m ^ 2 / (2 - v)) := by
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hd : 0 < 2 - (v : ℝ) := by linarith
  have hs : 0 < Real.sqrt ((v : ℝ) * (2 - v)) := Real.sqrt_pos.mpr (mul_pos hv0 hd)
  dsimp [logSquareFactor]
  rw [Real.exp_add]
  congr 1
  have he : -(1 / 2 : ℝ) * Real.log ((v : ℝ) * (2 - v)) =
      Real.log ((Real.sqrt ((v : ℝ) * (2 - v)))⁻¹) := by
    rw [Real.log_inv, Real.log_sqrt (mul_nonneg hv0.le hd.le)]
    ring
  rw [he, Real.exp_log (inv_pos.mpr hs)]

/-- The familiar inverse-square-root form, with integrability proved above. -/
theorem gaussian_square_integral (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hv2 : (v : ℝ) < 2) :
    (∫ x, gaussianPDFReal m v x ^ 2 / gaussianPDFReal 0 1 x) =
      (Real.sqrt ((v : ℝ) * (2 - v)))⁻¹ * Real.exp (m ^ 2 / (2 - v)) := by
  rw [integral_square_pdf_ratio m v hv hv2, exp_logSquareFactor m v hv hv2]

section Product

variable {ι : Type*} [Fintype ι]

theorem product_square_ratio_formula (m : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) :
    (∏ i, gaussianPDFReal (m i) (v i) (x i)) ^ 2 /
      (∏ i, gaussianPDFReal 0 1 (x i)) =
        ∏ i, gaussianPDFReal (m i) (v i) (x i) ^ 2 / gaussianPDFReal 0 1 (x i) := by
  simp only [Finset.prod_div_distrib, Finset.prod_pow]

theorem product_square_ratio_integrable (m : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (hv2 : ∀ i, (v i : ℝ) < 2) :
    Integrable (fun x => (∏ i, gaussianPDFReal (m i) (v i) (x i)) ^ 2 /
      (∏ i, gaussianPDFReal 0 1 (x i))) (volume : Measure (ι → ℝ)) := by
  simp_rw [product_square_ratio_formula]
  exact Integrable.fintype_prod fun i => square_pdf_ratio_integrable (m i) (v i) (hv i) (hv2 i)

/-- The multivariate diagonal version of the manuscript's Gaussian
square-integral formula, derived by Fubini from the scalar calculation. -/
theorem product_gaussian_square_integral (m : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (hv2 : ∀ i, (v i : ℝ) < 2) :
    (∫ x : ι → ℝ, (∏ i, gaussianPDFReal (m i) (v i) (x i)) ^ 2 /
      (∏ i, gaussianPDFReal 0 1 (x i))) =
      Real.exp (∑ i, logSquareFactor (m i) (v i)) := by
  simp_rw [product_square_ratio_formula]
  rw [integral_fintype_prod_volume_eq_prod (fun i (y : ℝ) =>
    gaussianPDFReal (m i) (v i) y ^ 2 / gaussianPDFReal 0 1 y)]
  simp_rw [integral_square_pdf_ratio _ _ (hv _) (hv2 _)]
  exact (Real.exp_sum _ _).symm

end Product

end GMM.GaussianEnergy

end

/-! ## GaussianEnergyNormalization -/
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GMM.GaussianEnergyNormalization

def cayley (θ : ℝ) : ℝ := (θ - 1) / (θ + 1)

def logEnergy (ρ θ u : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2 * cayley θ ^ 2) +
    ρ * (u / (θ + 1)) ^ 2 / (1 - ρ * cayley θ)

theorem one_sub_cayley {θ : ℝ} (hθ : 0 < θ) :
    1 - cayley θ = 2 / (θ + 1) := by
  dsimp [cayley]
  field_simp
  ring

theorem one_sub_mul_cayley (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    1 - ρ * cayley θ = (2 - (ρ - 1) * (θ - 1)) / (θ + 1) := by
  dsimp [cayley]
  field_simp
  ring

theorem one_sub_cayley_sq {θ : ℝ} (hθ : 0 < θ) :
    1 - cayley θ ^ 2 = 4 * θ / (θ + 1) ^ 2 := by
  dsimp [cayley]
  field_simp
  ring

theorem one_sub_cayley_sq_pos {θ : ℝ} (hθ : 0 < θ) : 0 < 1 - cayley θ ^ 2 := by
  rw [one_sub_cayley_sq hθ]
  positivity

/-- Exact determinant-factor normalization in a single eigenvalue. -/
theorem determinant_normalization (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (1 - ρ ^ 2 * cayley θ ^ 2) / (1 - cayley θ ^ 2) =
      1 - ((ρ ^ 2 - 1) / 4) * ((θ - 1) ^ 2 / θ) := by
  rw [one_sub_cayley_sq hθ]
  dsimp [cayley]
  field_simp
  ring

/-- Exact mean-factor normalization in a single eigenvalue. -/
theorem mean_normalization (ρ u : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hden : 2 - (ρ - 1) * (θ - 1) ≠ 0) :
    ρ * (u / (θ + 1)) ^ 2 / (1 - ρ * cayley θ) -
      (u / (θ + 1)) ^ 2 / (1 - cayley θ) =
        (ρ - 1) / 2 * (u ^ 2 / (2 - (ρ - 1) * (θ - 1))) := by
  rw [one_sub_mul_cayley ρ hθ, one_sub_cayley hθ]
  field_simp
  ring

/-- Eliminating C² by the actual unit-energy identity at rho=1 leads
to this precise difference of log energies. The algebra itself is unconditional
on any Hermite or Gaussian expansion claim. -/
theorem logEnergy_normalization (ρ u : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hdet : 1 - ρ ^ 2 * cayley θ ^ 2 ≠ 0)
    (hden : 2 - (ρ - 1) * (θ - 1) ≠ 0) :
    logEnergy ρ θ u - logEnergy 1 θ u =
      -(1 / 2 : ℝ) * Real.log (1 - ((ρ ^ 2 - 1) / 4) * ((θ - 1) ^ 2 / θ)) +
        (ρ - 1) / 2 * (u ^ 2 / (2 - (ρ - 1) * (θ - 1))) := by
  have hlog : Real.log (1 - ρ ^ 2 * cayley θ ^ 2) - Real.log (1 - cayley θ ^ 2) =
      Real.log (1 - ((ρ ^ 2 - 1) / 4) * ((θ - 1) ^ 2 / θ)) := by
    rw [← Real.log_div hdet (one_sub_cayley_sq_pos hθ).ne', determinant_normalization ρ hθ]
  have hmean := mean_normalization ρ u hθ hden
  dsimp [logEnergy]
  simp only [one_pow, one_mul]
  linarith

theorem rho_covariance_determinant_pos {K θ : ℝ}
    (hK : 1 ≤ K) (hθ : 0 < θ) (hlower : θ⁻¹ ≤ K) (hupper : θ ≤ K) :
    0 < 1 - HermiteParameters.rho K ^ 2 * cayley θ ^ 2 := by
  have hz := HermiteParameters.tilted_covariance_le hK hθ hlower hupper
  have hp : 0 < 1 - HermiteParameters.tilt K * HermiteParameters.covarianceEnergy θ := by
    linarith
  have hratio : 0 < (1 - HermiteParameters.rho K ^ 2 * cayley θ ^ 2) /
      (1 - cayley θ ^ 2) := by
    rw [determinant_normalization _ hθ]
    exact hp
  exact (div_pos_iff_of_pos_right (one_sub_cayley_sq_pos hθ)).mp hratio

theorem rho_abs_cayley_lt_one {K θ : ℝ}
    (hK : 1 ≤ K) (hθ : 0 < θ) (hlower : θ⁻¹ ≤ K) (hupper : θ ≤ K) :
    |HermiteParameters.rho K * cayley θ| < 1 := by
  have hp := rho_covariance_determinant_pos hK hθ hlower hupper
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (HermiteParameters.rho K * cayley θ - 1),
    sq_nonneg (HermiteParameters.rho K * cayley θ + 1)]

/-- The Gaussian square-integral formula has precisely this log energy
under the mean/covariance tilt used in the Hermite-coefficient argument. -/
theorem logSquareFactor_eq_logEnergy (ρ θ u : ℝ) (hρ : 0 ≤ ρ)
    (v : ℝ≥0) (hv : (v : ℝ) = 1 + ρ * cayley θ) :
    GaussianEnergy.logSquareFactor (Real.sqrt ρ * (u / (θ + 1))) v = logEnergy ρ θ u := by
  unfold GaussianEnergy.logSquareFactor logEnergy
  rw [hv]
  have hd : (1 + ρ * cayley θ) * (2 - (1 + ρ * cayley θ)) = 1 - ρ ^ 2 * cayley θ ^ 2 := by ring
  rw [hd, mul_pow, Real.sq_sqrt hρ]
  congr 1
  congr 1
  ring

theorem tilted_gaussian_square_integral (ρ θ u : ℝ) (hρ : 0 ≤ ρ)
    (v : ℝ≥0) (hv : (v : ℝ) = 1 + ρ * cayley θ)
    (hv0 : v ≠ 0) (hv2 : (v : ℝ) < 2) :
    (∫ x, gaussianPDFReal (Real.sqrt ρ * (u / (θ + 1))) v x ^ 2 /
      gaussianPDFReal 0 1 x) = Real.exp (logEnergy ρ θ u) := by
  rw [GaussianEnergy.integral_square_pdf_ratio _ v hv0 hv2,
    logSquareFactor_eq_logEnergy ρ θ u hρ v hv]

/-- The constant C is eliminated using the proved unit norm at rho=1.
No value or formula for C needs to be assumed separately. -/
theorem energy_normalization (C ρ θ u : ℝ)
    (hunit : C ^ 2 * Real.exp (logEnergy 1 θ u) = 1) :
    C ^ 2 * Real.exp (logEnergy ρ θ u) =
      Real.exp (logEnergy ρ θ u - logEnergy 1 θ u) := by
  rw [Real.exp_sub]
  apply (eq_div_iff (Real.exp_ne_zero _)).mpr
  calc
    C ^ 2 * Real.exp (logEnergy ρ θ u) * Real.exp (logEnergy 1 θ u) =
        (C ^ 2 * Real.exp (logEnergy 1 θ u)) * Real.exp (logEnergy ρ θ u) := by ring
    _ = _ := by rw [hunit, one_mul]

/-- The normalized log energy is exactly the expression whose spectral
bound is proved in HermiteParameters. -/
theorem rho_logEnergy_normalization {K θ : ℝ} (u : ℝ)
    (hK : 1 ≤ K) (hθ : 0 < θ) (hlower : θ⁻¹ ≤ K) (hupper : θ ≤ K) :
    logEnergy (HermiteParameters.rho K) θ u - logEnergy 1 θ u =
      -(1 / 2 : ℝ) * Real.log (1 - HermiteParameters.tilt K * HermiteParameters.covarianceEnergy θ) +
        (HermiteParameters.rho K - 1) / 2 *
          (u ^ 2 / HermiteParameters.meanDenominator K θ) := by
  have hd := HermiteParameters.meanDenominator_ge hK hupper
  exact logEnergy_normalization _ u hθ
    (rho_covariance_determinant_pos hK hθ hlower hupper).ne' (by
      change HermiteParameters.meanDenominator K θ ≠ 0
      linarith)

theorem sum_normalized_logEnergy {ι : Type*} [Fintype ι] {K : ℝ}
    (θ u : ι → ℝ) (hK : 1 ≤ K) (hθ : ∀ i, 0 < θ i)
    (hlower : ∀ i, (θ i)⁻¹ ≤ K) (hupper : ∀ i, θ i ≤ K) :
    (∑ i, logEnergy (HermiteParameters.rho K) (θ i) (u i)) -
      (∑ i, logEnergy 1 (θ i) (u i)) = HermiteParameters.logWeightedEnergy K θ u := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [rho_logEnergy_normalization _ hK (hθ _) (hlower _) (hupper _)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, HermiteParameters.logWeightedEnergy]

end GMM.GaussianEnergyNormalization

end

/-! ## HermiteApproximation -/
/-!
# Complete Gaussian Hermite basis and weighted orthogonal-series truncation

The normalized probabilists' Hermite polynomials are proved to form a complete
basis of the actual univariate Gaussian L² space. Completeness follows from
polynomial spanning, exponential moments, analytic moment-generating-function
uniqueness, and equality of the positive and negative measures associated to
an orthogonal L² function. Parseval and convergent Hermite expansion are derived.

An explicit degree-D polynomial has approximation error bounded by the tail
of its coefficient energy. Exponentially weighted coefficient energy yields
a geometric tail bound. The weighted energy bound for a particular Gaussian
square-root ratio is a separate analytic input; it is not inferred from
ordinary Parseval or orthonormality.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace GMM.HermiteApproximation

section Hilbert

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite orthogonal projection onto the selected feature indices. -/
def projection (e : ι → E) (f : E) (s : Finset ι) : E :=
  ∑ i ∈ s, inner ℝ (e i) f • e i

theorem projection_norm_sq (e : ι → E) (he : Orthonormal ℝ e)
    (f : E) (s : Finset ι) :
    ‖projection e f s‖ ^ 2 = ∑ i ∈ s, (inner ℝ (e i) f) ^ 2 := by
  have h := he.inner_sum (fun i => inner ℝ (e i) f) (fun i => inner ℝ (e i) f) s
  rw [real_inner_self_eq_norm_sq] at h
  simpa only [projection, conj_trivial, ← pow_two] using h

theorem inner_projection (e : ι → E) (f : E) (s : Finset ι) :
    inner ℝ f (projection e f s) = ∑ i ∈ s, (inner ℝ (e i) f) ^ 2 := by
  rw [projection, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right, real_inner_comm f (e i)]
  ring

/-- Exact finite-projection residual; completeness is not needed here. -/
theorem projection_error_eq (e : ι → E) (he : Orthonormal ℝ e)
    (f : E) (s : Finset ι) :
    ‖f - projection e f s‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ i ∈ s, (inner ℝ (e i) f) ^ 2 := by
  rw [norm_sub_sq_real, inner_projection, projection_norm_sq e he]
  ring

/-- Parseval for a function with a genuine convergent orthogonal expansion. -/
theorem parseval_of_expansion (e : ι → E) (f : E)
    (hexp : HasSum (fun i => inner ℝ (e i) f • e i) f) :
    HasSum (fun i => (inner ℝ (e i) f) ^ 2) (‖f‖ ^ 2) := by
  have h := hexp.mapL (innerSL ℝ f)
  convert h using 1
  · funext i
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm f (e i)]
    ring
  · exact (real_inner_self_eq_norm_sq f).symm

/-- The residual is exactly the coefficient energy on the omitted indices. -/
theorem projection_error_eq_tail_of_parseval (e : ι → E) (he : Orthonormal ℝ e)
    (f : E) (hp : HasSum (fun i => (inner ℝ (e i) f) ^ 2) (‖f‖ ^ 2))
    (s : Finset ι) :
    ‖f - projection e f s‖ ^ 2 =
      ∑' i : {i // i ∉ s}, (inner ℝ (e i.val) f) ^ 2 := by
  have hs := hp.summable.sum_add_tsum_subtype_compl s
  rw [hp.tsum_eq] at hs
  rw [projection_error_eq e he]
  linarith

theorem projection_error_eq_tail (e : ι → E) (he : Orthonormal ℝ e)
    (f : E) (hexp : HasSum (fun i => inner ℝ (e i) f • e i) f)
    (s : Finset ι) :
    ‖f - projection e f s‖ ^ 2 =
      ∑' i : {i // i ∉ s}, (inner ℝ (e i.val) f) ^ 2 :=
  projection_error_eq_tail_of_parseval e he f (parseval_of_expansion e f hexp) s

/-- Exponentially weighted coefficient energy controls the actual truncated
projection error.  The omitted indices have degree at least `D + 1`. -/
theorem weighted_projection_error_of_parseval (e : ι → E) (he : Orthonormal ℝ e)
    (f : E) (hp : HasSum (fun i => (inner ℝ (e i) f) ^ 2) (‖f‖ ^ 2))
    (degree : ι → ℕ) (D : ℕ) (s : Finset ι)
    (hdegree : ∀ i, i ∉ s → D + 1 ≤ degree i)
    {ρ B : ℝ} (hρ : 1 ≤ ρ)
    (hweighted : Summable (fun i => ρ ^ degree i * (inner ℝ (e i) f) ^ 2))
    (henergy : (∑' i, ρ ^ degree i * (inner ℝ (e i) f) ^ 2) ≤ B) :
    ‖f - projection e f s‖ ^ 2 ≤ B / ρ ^ (D + 1) := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have htail : ρ ^ (D + 1) *
      (∑' i : {i // i ∉ s}, (inner ℝ (e i.val) f) ^ 2) ≤
      ∑' i : {i // i ∉ s}, ρ ^ degree i.val * (inner ℝ (e i.val) f) ^ 2 := by
    rw [← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro i
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hρ (hdegree i.val i.property)) (sq_nonneg _)
    · exact (hp.summable.subtype fun i => i ∉ s).mul_left _
    · exact hweighted.subtype fun i => i ∉ s
  have hsplit := hweighted.sum_add_tsum_subtype_compl s
  have hfinite : 0 ≤ ∑ i ∈ s, ρ ^ degree i * (inner ℝ (e i) f) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hρ0.le _) (sq_nonneg _)
  have htailB : (∑' i : {i // i ∉ s}, ρ ^ degree i.val * (inner ℝ (e i.val) f) ^ 2) ≤ B := by
    linarith
  rw [projection_error_eq_tail_of_parseval e he f hp s]
  apply (le_div_iff₀ (pow_pos hρ0 _)).2
  simpa only [mul_comm] using htail.trans htailB

theorem weighted_projection_error (e : ι → E) (he : Orthonormal ℝ e)
    (f : E) (hexp : HasSum (fun i => inner ℝ (e i) f • e i) f)
    (degree : ι → ℕ) (D : ℕ) (s : Finset ι)
    (hdegree : ∀ i, i ∉ s → D + 1 ≤ degree i)
    {ρ B : ℝ} (hρ : 1 ≤ ρ)
    (hweighted : Summable (fun i => ρ ^ degree i * (inner ℝ (e i) f) ^ 2))
    (henergy : (∑' i, ρ ^ degree i * (inner ℝ (e i) f) ^ 2) ≤ B) :
    ‖f - projection e f s‖ ^ 2 ≤ B / ρ ^ (D + 1) :=
  weighted_projection_error_of_parseval e he f (parseval_of_expansion e f hexp)
    degree D s hdegree hρ hweighted henergy

/-- A bound on every finite weighted sum already gives the required
summability and tail estimate.  No summability convention can hide divergence. -/
theorem weighted_projection_error_of_finite_bounds (e : ι → E) (he : Orthonormal ℝ e)
    (f : E) (hexp : HasSum (fun i => inner ℝ (e i) f • e i) f)
    (degree : ι → ℕ) (D : ℕ) (s : Finset ι)
    (hdegree : ∀ i, i ∉ s → D + 1 ≤ degree i)
    {ρ B : ℝ} (hρ : 1 ≤ ρ)
    (henergy : ∀ t : Finset ι, (∑ i ∈ t, ρ ^ degree i * (inner ℝ (e i) f) ^ 2) ≤ B) :
    ‖f - projection e f s‖ ^ 2 ≤ B / ρ ^ (D + 1) := by
  have hn : 0 ≤ (fun i => ρ ^ degree i * (inner ℝ (e i) f) ^ 2) :=
    fun i => mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)
  exact weighted_projection_error e he f hexp degree D s hdegree hρ
    (summable_of_sum_le hn henergy) (Real.tsum_le_of_sum_le hn henergy)

/-- A complete Hilbert basis supplies the expansion hypothesis automatically. -/
theorem hilbertBasis_weighted_projection_error (b : HilbertBasis ι ℝ E)
    (f : E) (degree : ι → ℕ) (D : ℕ) (s : Finset ι)
    (hdegree : ∀ i, i ∉ s → D + 1 ≤ degree i)
    {ρ B : ℝ} (hρ : 1 ≤ ρ)
    (henergy : ∀ t : Finset ι, (∑ i ∈ t, ρ ^ degree i * (inner ℝ (b i) f) ^ 2) ≤ B) :
    ‖f - projection b f s‖ ^ 2 ≤ B / ρ ^ (D + 1) := by
  apply weighted_projection_error_of_finite_bounds b b.orthonormal f
    (by simpa only [b.repr_apply_apply] using b.hasSum_repr f) degree D s hdegree hρ henergy

end Hilbert

section ActualHermites

open Polynomial

/-- Every real polynomial is square-integrable under the actual Gaussian
reference measure. -/
theorem polynomial_memLp (p : Polynomial ℝ) :
    MemLp (fun x => p.eval x) 2 HermiteGaussian.standardDensity.toMeasure := by
  apply (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).2
  apply (HermiteGaussian.standardDensity.integrable_toMeasure_iff _).2
  convert HermiteGaussian.weighted_polynomial_integrable (p * p) using 1
  funext x
  simp only [HermiteGaussian.standardDensity, Polynomial.eval_mul, pow_two]

/-- The actual normalized Hermite polynomial as a vector in Gaussian `L²`. -/
def hermiteVector (n : ℕ) : Lp ℝ 2 HermiteGaussian.standardDensity.toMeasure :=
  (polynomial_memLp (HermiteGaussian.normalizedHe n)).toLp
    (fun x => (HermiteGaussian.normalizedHe n).eval x)

theorem hermiteVector_ae (n : ℕ) :
    hermiteVector n =ᵐ[HermiteGaussian.standardDensity.toMeasure]
      (fun x => (HermiteGaussian.normalizedHe n).eval x) :=
  (polynomial_memLp (HermiteGaussian.normalizedHe n)).coeFn_toLp

/-- Infinite-family orthonormality is derived from the actual Gaussian
integrals. This theorem deliberately makes no completeness assertion. -/
theorem hermiteVector_orthonormal : Orthonormal ℝ hermiteVector := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [L2.inner_def]
  calc
    (∫ x, inner ℝ (hermiteVector n x) (hermiteVector m x)
        ∂HermiteGaussian.standardDensity.toMeasure) =
      ∫ x, (HermiteGaussian.normalizedHe n).eval x * (HermiteGaussian.normalizedHe m).eval x
        ∂HermiteGaussian.standardDensity.toMeasure := by
      apply integral_congr_ae
      filter_upwards [hermiteVector_ae n, hermiteVector_ae m] with x hn hm
      simp [hn, hm, mul_comm]
    _ = ∫ x, HermiteGaussian.phi x * (HermiteGaussian.normalizedHe n).eval x *
        (HermiteGaussian.normalizedHe m).eval x := by
      rw [HermiteGaussian.standardDensity.integral_toMeasure]
      congr 1
      funext x
      change HermiteGaussian.phi x * (_ * _) = _
      ring
    _ = if n = m then 1 else 0 := HermiteGaussian.normalized_products_integral n m

/-- The coefficients are actual Gaussian `L²` inner products. -/
def coefficient (f : ℝ → ℝ) (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure)
    (n : ℕ) : ℝ := inner ℝ (hermiteVector n) (hf.toLp f)

theorem coefficient_eq_integral (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure) (n : ℕ) :
    coefficient f hf n = ∫ x, (HermiteGaussian.normalizedHe n).eval x * f x
      ∂HermiteGaussian.standardDensity.toMeasure := by
  rw [coefficient, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hermiteVector_ae n, hf.coeFn_toLp] with x hn hfx
  simp [hn, hfx, mul_comm]

theorem normalizedHe_natDegree_le (n : ℕ) :
    (HermiteGaussian.normalizedHe n).natDegree ≤ n := by
  unfold HermiteGaussian.normalizedHe
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [HermiteGaussian.he_eq_map_hermite]
  exact Polynomial.natDegree_map_le.trans_eq Polynomial.natDegree_hermite

/-- An actual polynomial, rather than an abstract projection vector. -/
def truncationPolynomial (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure) (D : ℕ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (D + 1), C (coefficient f hf n) * HermiteGaussian.normalizedHe n

theorem truncationPolynomial_natDegree_le (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure) (D : ℕ) :
    (truncationPolynomial f hf D).natDegree ≤ D := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((normalizedHe_natDegree_le n).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))

theorem truncationPolynomial_toLp (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure) (D : ℕ) :
    (polynomial_memLp (truncationPolynomial f hf D)).toLp
      (fun x => (truncationPolynomial f hf D).eval x) =
      projection hermiteVector (hf.toLp f) (Finset.range (D + 1)) := by
  apply Lp.ext
  refine (polynomial_memLp (truncationPolynomial f hf D)).coeFn_toLp.trans ?_
  have hsum : projection hermiteVector (hf.toLp f) (Finset.range (D + 1))
      =ᵐ[HermiteGaussian.standardDensity.toMeasure]
      (fun x => ∑ n ∈ Finset.range (D + 1),
        coefficient f hf n * (HermiteGaussian.normalizedHe n).eval x) := by
    unfold projection
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hterm : ∀ n ∈ Finset.range (D + 1),
        (inner ℝ (hermiteVector n) (hf.toLp f) • hermiteVector n :
          Lp ℝ 2 HermiteGaussian.standardDensity.toMeasure) =ᵐ[HermiteGaussian.standardDensity.toMeasure]
          (fun x => coefficient f hf n * (HermiteGaussian.normalizedHe n).eval x) := by
      intro n _
      filter_upwards [Lp.coeFn_smul (coefficient f hf n) (hermiteVector n), hermiteVector_ae n]
        with x hs hn
      simpa only [Pi.smul_apply, smul_eq_mul, hn, coefficient] using hs
    filter_upwards [eventuallyEq_sum hterm] with x hx
    simpa only [Finset.sum_apply] using hx
  apply Filter.EventuallyEq.trans _ hsum.symm
  apply Filter.Eventually.of_forall
  intro x
  simp only [truncationPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]

theorem integral_truncation_error_eq (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure) (D : ℕ) :
    (∫ x, (f x - (truncationPolynomial f hf D).eval x) ^ 2
        ∂HermiteGaussian.standardDensity.toMeasure) =
      ‖hf.toLp f - projection hermiteVector (hf.toLp f) (Finset.range (D + 1))‖ ^ 2 := by
  rw [SquareRoot.integral_sub_sq_eq_norm hf (polynomial_memLp _), truncationPolynomial_toLp]

/-- Actual degree-`D` Gaussian Hermite approximation from a coefficient
Parseval identity and a weighted coefficient-energy bound. This intermediate
form isolates the two analytic inputs. The later `hermite_parseval` theorem
supplies ordinary Parseval for every Gaussian L² function. -/
theorem univariate_polynomial_approximation (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure) (D : ℕ)
    (hparseval : HasSum (fun n => (coefficient f hf n) ^ 2)
      (∫ x, f x ^ 2 ∂HermiteGaussian.standardDensity.toMeasure))
    {ρ B : ℝ} (hρ : 1 ≤ ρ)
    (hweighted : Summable (fun n => ρ ^ n * (coefficient f hf n) ^ 2))
    (henergy : (∑' n, ρ ^ n * (coefficient f hf n) ^ 2) ≤ B) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D ∧
      (∫ x, (f x - P.eval x) ^ 2 ∂HermiteGaussian.standardDensity.toMeasure)
        ≤ B / ρ ^ (D + 1) := by
  refine ⟨truncationPolynomial f hf D, truncationPolynomial_natDegree_le f hf D, ?_⟩
  rw [integral_truncation_error_eq]
  have hp : HasSum (fun n => (inner ℝ (hermiteVector n) (hf.toLp f)) ^ 2) (‖hf.toLp f‖ ^ 2) := by
    rwa [SquareRoot.norm_toLp_sq_eq_integral hf]
  exact weighted_projection_error_of_parseval hermiteVector hermiteVector_orthonormal
    (hf.toLp f) hp id D (Finset.range (D + 1))
    (by intro n hn; exact Nat.le_of_not_lt (fun h => hn (Finset.mem_range.mpr h)))
    hρ hweighted henergy

end ActualHermites

/-- Finite measures with all exponential moments and identical polynomial
moments coincide. The proof uses analytic complex moment generating functions. -/
theorem finite_measure_eq_of_moments
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) μ)
    (hν : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) ν)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hμset : integrableExpSet id μ = Set.univ := by
    ext t
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq, Set.mem_univ, iff_true] using hμ t
  have hνset : integrableExpSet id ν = Set.univ := by
    ext t
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq, Set.mem_univ, iff_true] using hν t
  have hμ0 : (0 : ℂ).re ∈ interior (integrableExpSet id μ) := by simp [hμset]
  have hν0 : (0 : ℂ).re ∈ interior (integrableExpSet id ν) := by simp [hνset]
  have hd (n : ℕ) : iteratedDeriv n (complexMGF id μ) 0 =
      iteratedDeriv n (complexMGF id ν) 0 := by
    rw [iteratedDeriv_complexMGF hμ0 n, iteratedDeriv_complexMGF hν0 n]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal, hm n]
  have hseriesμ := (analyticAt_complexMGF hμ0).hasFPowerSeriesAt
  have hseriesν := (analyticAt_complexMGF hν0).hasFPowerSeriesAt
  have hevent : complexMGF id μ =ᶠ[𝓝 (0 : ℂ)] complexMGF id ν := by
    simp_rw [hd] at hseriesμ
    filter_upwards [hseriesμ.eventually_hasSum_sub, hseriesν.eventually_hasSum_sub] with z h1 h2
    exact h1.unique h2
  apply Measure.ext_of_complexMGF_id_eq
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) _ _ hevent
  · simpa only [hμset, interior_univ, Set.mem_univ, Set.ofPred_true] using
      (analyticOnNhd_complexMGF (X := id) (μ := μ))
  · simpa only [hνset, interior_univ, Set.mem_univ, Set.ofPred_true] using
      (analyticOnNhd_complexMGF (X := id) (μ := ν))

/-- Exponential-square integrability makes polynomial moments determine every
L² function: polynomial orthogonality forces the function to vanish almost everywhere. -/
theorem ae_eq_zero_of_polynomial_orthogonal
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpow : ∀ n : ℕ, MemLp (fun x : ℝ => x ^ n) 2 μ)
    (hexp : ∀ t : ℝ, MemLp (fun x => Real.exp (t * x)) 2 μ)
    (f : ℝ → ℝ) (hf : MemLp f 2 μ)
    (hzero : ∀ n : ℕ, (∫ x, f x * x ^ n ∂μ) = 0) : f =ᵐ[μ] 0 := by
  let fp : ℝ → ℝ := fun x => |f x| + f x
  let fm : ℝ → ℝ := fun x => |f x| - f x
  have hfp : MemLp fp 2 μ := hf.abs.add hf
  have hfm : MemLp fm 2 μ := hf.abs.sub hf
  have hfp0 (x : ℝ) : 0 ≤ fp x := by dsimp [fp]; linarith [neg_le_abs (f x)]
  have hfm0 (x : ℝ) : 0 ≤ fm x := by dsimp [fm]; exact sub_nonneg.mpr (le_abs_self _)
  let μp := μ.withDensity (fun x => ENNReal.ofReal (fp x))
  let μm := μ.withDensity (fun x => ENNReal.ofReal (fm x))
  have hfpint := MemLp.integrable (by norm_num : 1 ≤ (2 : ENNReal)) hfp
  have hfmint := MemLp.integrable (by norm_num : 1 ≤ (2 : ENNReal)) hfm
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hfpint.2
  have : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hfmint.2
  have hpint (g : ℝ → ℝ) : Integrable g μp ↔ Integrable (fun x => fp x * g x) μ := by
    dsimp [μp]
    rw [integrable_withDensity_iff_integrable_smul₀' hfpint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hfp0 _), smul_eq_mul]
  have hmint (g : ℝ → ℝ) : Integrable g μm ↔ Integrable (fun x => fm x * g x) μ := by
    dsimp [μm]
    rw [integrable_withDensity_iff_integrable_smul₀' hfmint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hfm0 _), smul_eq_mul]
  have hpformula (g : ℝ → ℝ) : (∫ x, g x ∂μp) = ∫ x, fp x * g x ∂μ := by
    dsimp [μp]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hfpint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hfp0 _), smul_eq_mul]
  have hmformula (g : ℝ → ℝ) : (∫ x, g x ∂μm) = ∫ x, fm x * g x ∂μ := by
    dsimp [μm]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hfmint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hfm0 _), smul_eq_mul]
  have hmeasure : μp = μm := by
    apply finite_measure_eq_of_moments
    · intro t
      exact (hpint _).2 (hfp.integrable_mul (hexp t))
    · intro t
      exact (hmint _).2 (hfm.integrable_mul (hexp t))
    · intro n
      rw [hpformula, hmformula]
      simp only [fp, fm, add_mul, sub_mul]
      have hiabs : Integrable (fun x => |f x| * x ^ n) μ := by
        convert hf.abs.integrable_mul (hpow n) using 1
        funext x
        simp only [Pi.mul_apply, Pi.abs_apply]
      have hif : Integrable (fun x => f x * x ^ n) μ := hf.integrable_mul (hpow n)
      rw [integral_add hiabs hif, integral_sub hiabs hif, hzero n]
      simp
  have heq := (withDensity_eq_iff_of_sigmaFinite
    hfpint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hfmint.aestronglyMeasurable.aemeasurable.ennreal_ofReal).1 hmeasure
  filter_upwards [heq] with x hx
  have hh := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal (hfp0 _), ENNReal.toReal_ofReal (hfm0 _)] at hh
  dsimp [fp, fm] at hh
  dsimp only [Pi.zero_apply]
  linarith

theorem standardDensity_toMeasure_eq : HermiteGaussian.standardDensity.toMeasure =
    HermiteGaussian.standardGaussian := by
  simp only [Density.toMeasure, HermiteGaussian.standardDensity, HermiteGaussian.standardGaussian,
    gaussianReal, one_ne_zero, ↓reduceIte, HermiteGaussian.phi]
  congr 1

theorem exponential_memLp (t : ℝ) :
    MemLp (fun x => Real.exp (t * x)) 2 HermiteGaussian.standardDensity.toMeasure := by
  rw [standardDensity_toMeasure_eq]
  change MemLp (fun x => Real.exp (t * x)) 2 (gaussianReal 0 1)
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have hexp := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * t)
  convert hexp using 1
  funext x
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem normalizedHe_degree (n : ℕ) : (HermiteGaussian.normalizedHe n).degree = n := by
  rw [HermiteGaussian.normalizedHe, Polynomial.degree_C_mul
    (inv_ne_zero (HermiteGaussian.factorial_sqrt_pos n).ne'), HermiteGaussian.he_eq_map_hermite,
    (Polynomial.hermite_monic n).degree_map, Polynomial.degree_hermite]

def hermiteSequence : Polynomial.Sequence ℝ where
  elems' := HermiteGaussian.normalizedHe
  degree_eq' := normalizedHe_degree

theorem normalizedHe_span :
    Submodule.span ℝ (Set.range HermiteGaussian.normalizedHe) = ⊤ := by
  apply hermiteSequence.span
  intro n
  apply isUnit_iff_ne_zero.mpr
  apply Polynomial.leadingCoeff_ne_zero.mpr
  exact hermiteSequence.ne_zero n

theorem polynomial_integral_orthogonal (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure)
    (horth : ∀ n, coefficient f hf n = 0) (p : Polynomial ℝ) :
    (∫ x, f x * p.eval x ∂HermiteGaussian.standardDensity.toMeasure) = 0 := by
  have hp : p ∈ Submodule.span ℝ (Set.range HermiteGaussian.normalizedHe) := by
    rw [normalizedHe_span]
    trivial
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n, rfl⟩ := hp
    simpa only [coefficient_eq_integral, mul_comm] using horth n
  | zero => simp
  | add p q _ _ hp hq =>
    have hiP : Integrable (fun x => f x * p.eval x) HermiteGaussian.standardDensity.toMeasure :=
      hf.integrable_mul (polynomial_memLp p)
    have hiQ : Integrable (fun x => f x * q.eval x) HermiteGaussian.standardDensity.toMeasure :=
      hf.integrable_mul (polynomial_memLp q)
    simp only [Polynomial.eval_add, mul_add]
    rw [integral_add hiP hiQ, hp, hq, add_zero]
  | smul c p _ hp =>
    simp only [Polynomial.eval_smul, smul_eq_mul]
    simp_rw [mul_left_comm (f _) c]
    rw [integral_const_mul, hp, mul_zero]

theorem hermite_orthogonal_eq_zero (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure)
    (horth : ∀ n, coefficient f hf n = 0) :
    f =ᵐ[HermiteGaussian.standardDensity.toMeasure] 0 := by
  apply ae_eq_zero_of_polynomial_orthogonal HermiteGaussian.standardDensity.toMeasure _
    exponential_memLp f hf
  · intro n
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
      polynomial_integral_orthogonal f hf horth (Polynomial.X ^ n)
  · intro n
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using polynomial_memLp (Polynomial.X ^ n)

theorem hermite_span_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range hermiteVector))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply Lp.ext
  have hz : (f : ℝ → ℝ) =ᵐ[HermiteGaussian.standardDensity.toMeasure] 0 := by
    apply hermite_orthogonal_eq_zero f (Lp.memLp f)
    intro n
    unfold coefficient
    rw [Lp.toLp_coeFn]
    exact (Submodule.mem_orthogonal _ f).1 hf (hermiteVector n)
      (Submodule.subset_span ⟨n, rfl⟩)
  exact hz.trans (Lp.coeFn_zero ℝ 2 HermiteGaussian.standardDensity.toMeasure).symm

/-- The actual normalized probabilists' Hermite polynomials form a complete
orthonormal basis of the actual Gaussian L² space. -/
def hermiteBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 HermiteGaussian.standardDensity.toMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot hermiteVector_orthonormal hermite_span_orthogonal_eq_bot

theorem hermiteBasis_apply (n : ℕ) : hermiteBasis n = hermiteVector n := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hermiteVector_orthonormal
    hermite_span_orthogonal_eq_bot) n

theorem hermite_expansion (f : Lp ℝ 2 HermiteGaussian.standardDensity.toMeasure) :
    HasSum (fun n => inner ℝ (hermiteVector n) f • hermiteVector n) f := by
  simpa only [hermiteBasis.repr_apply_apply, hermiteBasis_apply] using hermiteBasis.hasSum_repr f

/-- Parseval is proved for every actual square-integrable Gaussian function;
no completeness or coefficient identity is assumed. -/
theorem hermite_parseval (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure) :
    HasSum (fun n => (coefficient f hf n) ^ 2)
      (∫ x, f x ^ 2 ∂HermiteGaussian.standardDensity.toMeasure) := by
  have hh := parseval_of_expansion hermiteVector (hf.toLp f) (hermite_expansion (hf.toLp f))
  rw [SquareRoot.norm_toLp_sq_eq_integral hf] at hh
  exact hh

theorem univariate_polynomial_approximation_of_weighted_energy (f : ℝ → ℝ)
    (hf : MemLp f 2 HermiteGaussian.standardDensity.toMeasure) (D : ℕ)
    {ρ B : ℝ} (hρ : 1 ≤ ρ)
    (hweighted : Summable (fun n => ρ ^ n * (coefficient f hf n) ^ 2))
    (henergy : (∑' n, ρ ^ n * (coefficient f hf n) ^ 2) ≤ B) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D ∧
      (∫ x, (f x - P.eval x) ^ 2 ∂HermiteGaussian.standardDensity.toMeasure)
        ≤ B / ρ ^ (D + 1) :=
  univariate_polynomial_approximation f hf D (hermite_parseval f hf) hρ hweighted henergy


end GMM.HermiteApproximation

end

/-! ## GaussianHermite -/
noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Topology NNReal

namespace GMM.GaussianHermite

/-- Polynomial expectation under an actual Gaussian with arbitrary positive variance. -/
def expectation (m : ℝ) (v : ℝ≥0) (p : Polynomial ℝ) : ℝ :=
  ∫ x, p.eval x ∂gaussianReal m v

theorem polynomial_integrable (m : ℝ) (v : ℝ≥0) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) (gaussianReal m v) := by
  have hp (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal m v) := by
    simpa using (integrable_pow_of_mem_interior_integrableExpSet
      (X := id) (μ := gaussianReal m v) (by simp) n)
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun n _ => (hp n).const_mul (p.coeff n)

theorem weighted_polynomial_integrable (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (p : Polynomial ℝ) :
    Integrable (fun x => gaussianPDFReal m v x * p.eval x) (volume : Measure ℝ) := by
  have hp := polynomial_integrable m v p
  rw [gaussianReal_of_var_ne_zero m hv] at hp
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF m v) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp hp
  simpa only [toReal_gaussianPDF, smul_eq_mul] using h

theorem expectation_eq_weighted (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (p : Polynomial ℝ) :
    expectation m v p = ∫ x, gaussianPDFReal m v x * p.eval x :=
  integral_gaussianReal_eq_integral_smul hv

theorem expectation_add (m : ℝ) (v : ℝ≥0) (p q : Polynomial ℝ) :
    expectation m v (p + q) = expectation m v p + expectation m v q := by
  simp only [expectation, Polynomial.eval_add]
  exact integral_add (polynomial_integrable m v p) (polynomial_integrable m v q)

theorem expectation_sub (m : ℝ) (v : ℝ≥0) (p q : Polynomial ℝ) :
    expectation m v (p - q) = expectation m v p - expectation m v q := by
  simp only [expectation, Polynomial.eval_sub]
  exact integral_sub (polynomial_integrable m v p) (polynomial_integrable m v q)

theorem expectation_C_mul (m : ℝ) (v : ℝ≥0) (c : ℝ) (p : Polynomial ℝ) :
    expectation m v (C c * p) = c * expectation m v p := by
  simp only [expectation, Polynomial.eval_mul, Polynomial.eval_C, integral_const_mul]

@[simp] theorem expectation_zero (m : ℝ) (v : ℝ≥0) : expectation m v 0 = 0 := by
  simp [expectation]

@[simp] theorem expectation_one (m : ℝ) (v : ℝ≥0) : expectation m v 1 = 1 := by
  simp [expectation]

@[simp] theorem expectation_X (m : ℝ) (v : ℝ≥0) : expectation m v X = m := by
  simp [expectation]

theorem hasDerivAt_pdf (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal m v)
      (-(x - m) / (v : ℝ) * gaussianPDFReal m v x) x := by
  have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have he : HasDerivAt (fun y : ℝ => -(y - m) ^ 2 / (2 * v)) (-(x - m) / v) x := by
    convert ((((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (2 * v)) using 1
    · funext y
      simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
    · norm_num
      field_simp
      ring
  unfold gaussianPDFReal
  convert he.exp.const_mul (Real.sqrt (2 * Real.pi * v))⁻¹ using 1
  ring

/-- Gaussian integration by parts, with every polynomial integrability proof
supplied by the actual Gaussian exponential moments. -/
theorem stein_polynomial (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (p : Polynomial ℝ) :
    expectation m v (X * p) = m * expectation m v p +
      (v : ℝ) * expectation m v p.derivative := by
  have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hi : Integrable (fun x => p.eval x *
      (-(x - m) / (v : ℝ) * gaussianPDFReal m v x)) := by
    convert (weighted_polynomial_integrable m v hv ((X - C m) * p)).const_mul (-(v : ℝ)⁻¹) using 1
    funext x
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hd : Integrable (fun x => p.derivative.eval x * gaussianPDFReal m v x) := by
    simpa only [mul_comm] using weighted_polynomial_integrable m v hv p.derivative
  have hprod : Integrable (fun x => p.eval x * gaussianPDFReal m v x) := by
    simpa only [mul_comm] using weighted_polynomial_integrable m v hv p
  have hb := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => p.eval x) (v := gaussianPDFReal m v)
    (u' := fun x => p.derivative.eval x)
    (v' := fun x => -(x - m) / (v : ℝ) * gaussianPDFReal m v x)
    (fun x _ => p.hasDerivAt x) (fun x _ => hasDerivAt_pdf m v hv x) hi hd hprod
  have hleft : (fun x => p.eval x * (-(x - m) / (v : ℝ) * gaussianPDFReal m v x)) =
      (fun x => -(v : ℝ)⁻¹ * (gaussianPDFReal m v x * ((X - C m) * p).eval x)) := by
    funext x
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hleft, integral_const_mul, ← expectation_eq_weighted m v hv] at hb
  have hright : (∫ x, p.derivative.eval x * gaussianPDFReal m v x) =
      expectation m v p.derivative := by
    rw [expectation_eq_weighted m v hv]
    congr 1
    funext x
    ring
  rw [hright, sub_mul, expectation_sub, expectation_C_mul] at hb
  have hbmul := congrArg (fun z : ℝ => (v : ℝ) * z) hb
  field_simp [hv0] at hbmul
  linarith

theorem expectation_he_succ (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (n : ℕ) :
    expectation m v (HermiteGaussian.he (n + 1)) =
      m * expectation m v (HermiteGaussian.he n) +
      ((v : ℝ) - 1) * expectation m v (HermiteGaussian.he n).derivative := by
  rw [HermiteGaussian.he_succ, expectation_sub, stein_polynomial m v hv]
  ring

/-- The exact Gaussian Hermite recurrence. -/
theorem expectation_he_succ_succ (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (n : ℕ) :
    expectation m v (HermiteGaussian.he (n + 2)) =
      m * expectation m v (HermiteGaussian.he (n + 1)) +
      ((v : ℝ) - 1) * (n + 1 : ℝ) * expectation m v (HermiteGaussian.he n) := by
  rw [show n + 2 = (n + 1) + 1 by omega, expectation_he_succ m v hv,
    HermiteGaussian.derivative_he_succ, expectation_C_mul]
  ring

/-- Scaling the Gaussian mean by s and its variance displacement from 1 by s²
scales the degree-n Hermite expectation exactly by sⁿ. -/
theorem expectation_he_scale (m s : ℝ) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvar : (w : ℝ) - 1 = s ^ 2 * ((v : ℝ) - 1)) (n : ℕ) :
    expectation (s * m) w (HermiteGaussian.he n) =
      s ^ n * expectation m v (HermiteGaussian.he n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [HermiteGaussian.he, expectation_X]
  | more n hn hn1 =>
    rw [expectation_he_succ_succ (s * m) w hw,
      expectation_he_succ_succ m v hv, hn, hn1, hvar]
    ring

theorem expectation_normalizedHe_scale (m s : ℝ) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvar : (w : ℝ) - 1 = s ^ 2 * ((v : ℝ) - 1)) (n : ℕ) :
    expectation (s * m) w (HermiteGaussian.normalizedHe n) =
      s ^ n * expectation m v (HermiteGaussian.normalizedHe n) := by
  rw [HermiteGaussian.normalizedHe, expectation_C_mul, expectation_C_mul,
    expectation_he_scale m s v w hv hw hvar]
  ring

/-- A Gaussian density, with the nonzero-variance requirement explicit. -/
def gaussianDensity (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) : Density (volume : Measure ℝ) where
  toFun := gaussianPDFReal m v
  nonneg := gaussianPDFReal_nonneg m v
  integrable := integrable_gaussianPDFReal m v
  mass_one := integral_gaussianPDFReal_eq_one m hv

def rootRatio (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.sqrt (gaussianPDFReal m v x / gaussianPDFReal 0 1 x)

theorem rootRatio_memLp (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    MemLp (rootRatio m v) 2 HermiteGaussian.standardDensity.toMeasure :=
  Density.sqrt_ratio_memLp (gaussianDensity m v hv) HermiteGaussian.standardDensity
    HermiteGaussian.standardDensity_pos

theorem integral_rootRatio_sq (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x, rootRatio m v x ^ 2 ∂HermiteGaussian.standardDensity.toMeasure) = 1 :=
  Density.integral_sqrt_ratio_sq (gaussianDensity m v hv) HermiteGaussian.standardDensity
    HermiteGaussian.standardDensity_pos

/-- A scaled Gaussian-to-reference density ratio. This is the function whose
Hermite coefficients acquire the degree-dependent rho weights. -/
def scaledRatio (C m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  C * gaussianPDFReal m v x / gaussianPDFReal 0 1 x

theorem scaledRatio_memLp (C m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hv2 : (v : ℝ) < 2) :
    MemLp (scaledRatio C m v) 2 HermiteGaussian.standardDensity.toMeasure := by
  have hcont : Continuous (scaledRatio C m v) := by
    unfold scaledRatio
    exact (continuous_const.mul (by unfold gaussianPDFReal; fun_prop)).div
      (by unfold gaussianPDFReal; fun_prop)
      (fun x => (gaussianPDFReal_pos 0 1 x (by simp)).ne')
  apply (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2
  apply (HermiteGaussian.standardDensity.integrable_toMeasure_iff _).2
  convert (GaussianEnergy.square_pdf_ratio_integrable m v hv hv2).const_mul (C ^ 2) using 1
  funext x
  change gaussianPDFReal 0 1 x * (C * gaussianPDFReal m v x / gaussianPDFReal 0 1 x) ^ 2 = _
  field_simp [(gaussianPDFReal_pos 0 1 x (by simp)).ne']

 theorem integral_scaledRatio_sq (C m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hv2 : (v : ℝ) < 2) :
    (∫ x, scaledRatio C m v x ^ 2 ∂HermiteGaussian.standardDensity.toMeasure) =
      C ^ 2 * Real.exp (GaussianEnergy.logSquareFactor m v) := by
  rw [HermiteGaussian.standardDensity.integral_toMeasure]
  have heq : (fun x => HermiteGaussian.standardDensity x * scaledRatio C m v x ^ 2) =
      (fun x => C ^ 2 * (gaussianPDFReal m v x ^ 2 / gaussianPDFReal 0 1 x)) := by
    funext x
    change gaussianPDFReal 0 1 x * (C * gaussianPDFReal m v x / gaussianPDFReal 0 1 x) ^ 2 = _
    field_simp [(gaussianPDFReal_pos 0 1 x (by simp)).ne']
  rw [heq, integral_const_mul, GaussianEnergy.integral_square_pdf_ratio m v hv hv2]

theorem coefficient_scaledRatio (C m : ℝ) (v : ℝ≥0)
    (hv : v ≠ 0) (hf : MemLp (scaledRatio C m v) 2 HermiteGaussian.standardDensity.toMeasure)
    (n : ℕ) : HermiteApproximation.coefficient (scaledRatio C m v) hf n =
      C * expectation m v (HermiteGaussian.normalizedHe n) := by
  rw [HermiteApproximation.coefficient_eq_integral,
    HermiteGaussian.standardDensity.integral_toMeasure, expectation_eq_weighted m v hv,
    ← integral_const_mul]
  congr 1
  funext x
  change gaussianPDFReal 0 1 x * ((HermiteGaussian.normalizedHe n).eval x *
    (C * gaussianPDFReal m v x / gaussianPDFReal 0 1 x)) = _
  field_simp [(gaussianPDFReal_pos 0 1 x (by simp)).ne']

 theorem coefficient_scaledRatio_scale (C m s : ℝ) (v w : ℝ≥0)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hvar : (w : ℝ) - 1 = s ^ 2 * ((v : ℝ) - 1))
    (hf : MemLp (scaledRatio C m v) 2 HermiteGaussian.standardDensity.toMeasure)
    (hg : MemLp (scaledRatio C (s * m) w) 2 HermiteGaussian.standardDensity.toMeasure)
    (n : ℕ) : HermiteApproximation.coefficient (scaledRatio C (s * m) w) hg n =
      s ^ n * HermiteApproximation.coefficient (scaledRatio C m v) hf n := by
  rw [coefficient_scaledRatio C (s * m) w hw hg, coefficient_scaledRatio C m v hv hf,
    expectation_normalizedHe_scale m s v w hv hw hvar]
  ring

def tiltedMean (m : ℝ) (θ : ℝ≥0) : ℝ := m / ((θ : ℝ) + 1)

def tiltedVariance (θ : ℝ≥0) : ℝ≥0 :=
  ⟨2 * (θ : ℝ) / ((θ : ℝ) + 1), div_nonneg (by positivity) (by positivity)⟩

@[simp] theorem coe_tiltedVariance (θ : ℝ≥0) :
    (tiltedVariance θ : ℝ) = 2 * (θ : ℝ) / ((θ : ℝ) + 1) := rfl

theorem tiltedVariance_pos (θ : ℝ≥0) (hθ : θ ≠ 0) : 0 < (tiltedVariance θ : ℝ) := by
  rw [coe_tiltedVariance]
  have hθ0 : 0 < (θ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hθ)
  positivity

theorem tiltedVariance_ne_zero (θ : ℝ≥0) (hθ : θ ≠ 0) : tiltedVariance θ ≠ 0 :=
  NNReal.coe_ne_zero.mp (tiltedVariance_pos θ hθ).ne'

theorem tiltedVariance_lt_two (θ : ℝ≥0) : (tiltedVariance θ : ℝ) < 2 := by
  rw [coe_tiltedVariance]
  apply (div_lt_iff₀ (by positivity : 0 < (θ : ℝ) + 1)).2
  linarith

def tiltLogConstant (m : ℝ) (θ : ℝ≥0) : ℝ :=
  (Real.log (tiltedVariance θ : ℝ) - Real.log (θ : ℝ) / 2) / 2 -
    m ^ 2 / (4 * ((θ : ℝ) + 1))

def tiltConstant (m : ℝ) (θ : ℝ≥0) : ℝ := Real.exp (tiltLogConstant m θ)

theorem tiltConstant_pos (m : ℝ) (θ : ℝ≥0) : 0 < tiltConstant m θ := Real.exp_pos _

/-- Completing the square for sqrt(g/phi)*phi, with a concrete positive
normalizing factor and the exact tilted Gaussian mean and variance. -/
theorem rootRatio_times_phi (m : ℝ) (θ : ℝ≥0) (hθ : θ ≠ 0) (x : ℝ) :
    rootRatio m θ x * gaussianPDFReal 0 1 x =
      tiltConstant m θ * gaussianPDFReal (tiltedMean m θ) (tiltedVariance θ) x := by
  have hθ0 : 0 < (θ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hθ)
  have hv := tiltedVariance_ne_zero θ hθ
  have hg := gaussianPDFReal_pos m θ x hθ
  have hphi := gaussianPDFReal_pos 0 1 x (by simp)
  have hroot : 0 < rootRatio m θ x := Real.sqrt_pos.mpr (div_pos hg hphi)
  have ht := gaussianPDFReal_pos (tiltedMean m θ) (tiltedVariance θ) x hv
  apply Real.log_injOn_pos (mul_pos hroot hphi) (mul_pos (tiltConstant_pos m θ) ht)
  rw [Real.log_mul hroot.ne' hphi.ne', Real.log_mul (tiltConstant_pos m θ).ne' ht.ne']
  rw [rootRatio, Real.log_sqrt (div_nonneg hg.le hphi.le), Real.log_div hg.ne' hphi.ne',
    tiltConstant, Real.log_exp, GaussianEnergy.log_pdf m θ hθ,
    GaussianEnergy.log_pdf 0 1 (by simp), GaussianEnergy.log_pdf _ _ hv]
  simp only [NNReal.coe_one, Real.log_one, add_zero, sub_zero, mul_one]
  unfold tiltLogConstant tiltedMean
  rw [coe_tiltedVariance]
  field_simp
  ring

theorem rootRatio_eq_scaledRatio (m : ℝ) (θ : ℝ≥0) (hθ : θ ≠ 0) :
    rootRatio m θ = scaledRatio (tiltConstant m θ) (tiltedMean m θ) (tiltedVariance θ) := by
  funext x
  apply (eq_div_iff (gaussianPDFReal_pos 0 1 x (by simp)).ne').2
  exact rootRatio_times_phi m θ hθ x

/-- Weighted coefficient energy is ordinary Parseval for the transformed
Gaussian ratio. Summability and its exact value are both conclusions. -/
theorem scaledRatio_weighted_hasSum (C m ρ : ℝ) (hρ : 0 ≤ ρ) (v w : ℝ≥0)
    (hv : v ≠ 0) (hv2 : (v : ℝ) < 2) (hw : w ≠ 0) (hw2 : (w : ℝ) < 2)
    (hvar : (w : ℝ) - 1 = ρ * ((v : ℝ) - 1)) :
    HasSum (fun n => ρ ^ n * (HermiteApproximation.coefficient (scaledRatio C m v)
      (scaledRatio_memLp C m v hv hv2) n) ^ 2)
      (C ^ 2 * Real.exp (GaussianEnergy.logSquareFactor (Real.sqrt ρ * m) w)) := by
  let hf := scaledRatio_memLp C m v hv hv2
  let hg := scaledRatio_memLp C (Real.sqrt ρ * m) w hw hw2
  have hp := HermiteApproximation.hermite_parseval (scaledRatio C (Real.sqrt ρ * m) w) hg
  rw [integral_scaledRatio_sq C (Real.sqrt ρ * m) w hw hw2] at hp
  have hvar' : (w : ℝ) - 1 = (Real.sqrt ρ) ^ 2 * ((v : ℝ) - 1) := by
    rw [Real.sq_sqrt hρ]
    exact hvar
  convert hp using 1
  funext n
  rw [coefficient_scaledRatio_scale C m (Real.sqrt ρ) v w hv hw hvar' hf hg n,
    mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt hρ]

theorem coe_tiltedVariance_eq_one_add (θ : ℝ≥0) :
    (tiltedVariance θ : ℝ) = 1 + GaussianEnergyNormalization.cayley (θ : ℝ) := by
  rw [coe_tiltedVariance]
  unfold GaussianEnergyNormalization.cayley
  field_simp
  ring

/-- The positive variance of the rho-transformed tilted Gaussian. -/
def weightedVariance (ρ : ℝ) (θ : ℝ≥0)
    (h : |ρ * GaussianEnergyNormalization.cayley (θ : ℝ)| < 1) : ℝ≥0 :=
  ⟨1 + ρ * GaussianEnergyNormalization.cayley (θ : ℝ), by
    have hh := (abs_lt.mp h).1
    linarith⟩

@[simp] theorem coe_weightedVariance (ρ : ℝ) (θ : ℝ≥0)
    (h : |ρ * GaussianEnergyNormalization.cayley (θ : ℝ)| < 1) :
    (weightedVariance ρ θ h : ℝ) = 1 + ρ * GaussianEnergyNormalization.cayley (θ : ℝ) := rfl

theorem weightedVariance_ne_zero (ρ : ℝ) (θ : ℝ≥0)
    (h : |ρ * GaussianEnergyNormalization.cayley (θ : ℝ)| < 1) :
    weightedVariance ρ θ h ≠ 0 := by
  apply NNReal.coe_ne_zero.mp
  rw [coe_weightedVariance]
  have hh := (abs_lt.mp h).1
  linarith

theorem weightedVariance_lt_two (ρ : ℝ) (θ : ℝ≥0)
    (h : |ρ * GaussianEnergyNormalization.cayley (θ : ℝ)| < 1) :
    (weightedVariance ρ θ h : ℝ) < 2 := by
  rw [coe_weightedVariance]
  have hh := (abs_lt.mp h).2
  linarith

/-- The normalization at rho=1 follows from the actual unit norm of sqrt(g/phi). -/
theorem tilt_unit_energy (m : ℝ) (θ : ℝ≥0) (hθ : θ ≠ 0) :
    tiltConstant m θ ^ 2 * Real.exp (GaussianEnergyNormalization.logEnergy 1 (θ : ℝ) m) = 1 := by
  have hu := integral_rootRatio_sq m θ hθ
  rw [rootRatio_eq_scaledRatio m θ hθ,
    integral_scaledRatio_sq _ _ _ (tiltedVariance_ne_zero θ hθ) (tiltedVariance_lt_two θ)] at hu
  have he : GaussianEnergy.logSquareFactor (tiltedMean m θ) (tiltedVariance θ) =
      GaussianEnergyNormalization.logEnergy 1 (θ : ℝ) m := by
    simpa only [Real.sqrt_one, one_mul, tiltedMean] using
      GaussianEnergyNormalization.logSquareFactor_eq_logEnergy 1 (θ : ℝ) m (by norm_num)
        (tiltedVariance θ) (by simpa only [one_mul] using coe_tiltedVariance_eq_one_add θ)
  rwa [he] at hu

/-- Exact exponentially weighted Hermite energy of the actual Gaussian
square-root ratio. This theorem proves the coefficient-series convergence
and identity using completeness, Stein scaling, and Gaussian integrals. -/
theorem rootRatio_weighted_hasSum (m ρ : ℝ) (θ : ℝ≥0) (hθ : θ ≠ 0) (hρ : 0 ≤ ρ)
    (hdom : |ρ * GaussianEnergyNormalization.cayley (θ : ℝ)| < 1) :
    HasSum (fun n => ρ ^ n * (HermiteApproximation.coefficient (rootRatio m θ)
      (rootRatio_memLp m θ hθ) n) ^ 2)
      (Real.exp (GaussianEnergyNormalization.logEnergy ρ (θ : ℝ) m -
        GaussianEnergyNormalization.logEnergy 1 (θ : ℝ) m)) := by
  let w := weightedVariance ρ θ hdom
  have hw : w ≠ 0 := weightedVariance_ne_zero ρ θ hdom
  have hw2 : (w : ℝ) < 2 := weightedVariance_lt_two ρ θ hdom
  have hv : tiltedVariance θ ≠ 0 := tiltedVariance_ne_zero θ hθ
  have hv2 := tiltedVariance_lt_two θ
  have hvar : (w : ℝ) - 1 = ρ * ((tiltedVariance θ : ℝ) - 1) := by
    rw [coe_tiltedVariance_eq_one_add]
    change 1 + ρ * GaussianEnergyNormalization.cayley (θ : ℝ) - 1 = _
    ring
  have hp := scaledRatio_weighted_hasSum (tiltConstant m θ) (tiltedMean m θ) ρ hρ
    (tiltedVariance θ) w hv hv2 hw hw2 hvar
  have he : GaussianEnergy.logSquareFactor (Real.sqrt ρ * tiltedMean m θ) w =
      GaussianEnergyNormalization.logEnergy ρ (θ : ℝ) m := by
    exact GaussianEnergyNormalization.logSquareFactor_eq_logEnergy ρ (θ : ℝ) m hρ w rfl
  rw [he, GaussianEnergyNormalization.energy_normalization _ _ _ _ (tilt_unit_energy m θ hθ)] at hp
  convert hp using 1
  funext n
  simp only [HermiteApproximation.coefficient_eq_integral, rootRatio_eq_scaledRatio m θ hθ]

/-- The manuscript's rho choice lies in the convergence domain under the
relative covariance bounds. -/
theorem paper_rootRatio_weighted_hasSum (m : ℝ) (θ : ℝ≥0) (hθ : θ ≠ 0)
    {K : ℝ} (hK : 1 ≤ K) (hlower : (θ : ℝ)⁻¹ ≤ K) (hupper : (θ : ℝ) ≤ K) :
    HasSum (fun n => HermiteParameters.rho K ^ n *
      (HermiteApproximation.coefficient (rootRatio m θ) (rootRatio_memLp m θ hθ) n) ^ 2)
      (Real.exp (GaussianEnergyNormalization.logEnergy (HermiteParameters.rho K) (θ : ℝ) m -
        GaussianEnergyNormalization.logEnergy 1 (θ : ℝ) m)) := by
  have hθ0 : 0 < (θ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hθ)
  exact rootRatio_weighted_hasSum m (HermiteParameters.rho K) θ hθ
    (by have := HermiteParameters.rho_gt_one hK; linarith)
    (GaussianEnergyNormalization.rho_abs_cayley_lt_one hK hθ0 hlower hupper)

/-- The full quantitative scalar Gaussian square-root approximation theorem.
The original explicit degree threshold implies existence of an actual polynomial,
with no coefficient, completeness, or approximation hypothesis. -/
theorem univariate_gaussian_approximation (m : ℝ) (θ : ℝ≥0) (hθ : θ ≠ 0)
    {K η : ℝ} (D : ℕ) (hK : 1 ≤ K) (hη : 0 < η)
    (hlower : (θ : ℝ)⁻¹ ≤ K) (hupper : (θ : ℝ) ≤ K)
    (hD : (15 / 16 : ℝ) * K * ((θ : ℝ) - 1) ^ 2 + m ^ 2 / 2 +
      6 * K * Real.log (1 / η) ≤ (D : ℝ) + 1) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D ∧
      (∫ x, (rootRatio m θ x - P.eval x) ^ 2 ∂HermiteGaussian.standardDensity.toMeasure)
        ≤ η ^ 2 := by
  have hK0 : 0 < K := by linarith
  have hθ0 : 0 < (θ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hθ)
  have hρ1 := HermiteParameters.rho_gt_one hK
  have hρ : 0 < HermiteParameters.rho K := by linarith
  have hp := paper_rootRatio_weighted_hasSum m θ hθ hK hlower hupper
  obtain ⟨P, hPD, hP⟩ := HermiteApproximation.univariate_polynomial_approximation_of_weighted_energy
    (rootRatio m θ) (rootRatio_memLp m θ hθ) D hρ1.le hp.summable hp.tsum_eq.le
  refine ⟨P, hPD, hP.trans ?_⟩
  have hden : HermiteParameters.rho K ^ (D + 1) =
      Real.exp (((D : ℝ) + 1) * Real.log (HermiteParameters.rho K)) := by
    rw [add_mul, Real.exp_add, Real.exp_nat_mul, one_mul, Real.exp_log hρ, pow_succ]
  rw [hden, ← Real.exp_sub]
  apply (Real.exp_le_exp.mpr (show
    GaussianEnergyNormalization.logEnergy (HermiteParameters.rho K) (θ : ℝ) m -
      GaussianEnergyNormalization.logEnergy 1 (θ : ℝ) m -
      ((D : ℝ) + 1) * Real.log (HermiteParameters.rho K) ≤
      (5 / 16 : ℝ) * ((θ : ℝ) - 1) ^ 2 + m ^ 2 / (6 * K) -
        ((D : ℝ) + 1) / (3 * K) from ?_)).trans
      (Parameters.exp_error_le_sq_of_degree hK0 hη hD)
  have he : GaussianEnergyNormalization.logEnergy (HermiteParameters.rho K) (θ : ℝ) m -
      GaussianEnergyNormalization.logEnergy 1 (θ : ℝ) m ≤
      (5 / 16 : ℝ) * ((θ : ℝ) - 1) ^ 2 + m ^ 2 / (6 * K) := by
    rw [GaussianEnergyNormalization.rho_logEnergy_normalization m hK hθ0 hlower hupper]
    exact add_le_add (HermiteParameters.covariance_log_factor_le hK hθ0 hlower hupper)
      (HermiteParameters.mean_factor_le hK hupper)
  have hl := mul_le_mul_of_nonneg_left (HermiteParameters.log_rho_lower_bound hK)
    (show 0 ≤ (D : ℝ) + 1 by positivity)
  simp only [mul_one_div] at hl
  linarith

/-- The same theorem in the reference-weighted Lebesgue-integral convention
used by the original square-root approximation assumption. -/
theorem univariate_gaussian_approximation_weighted (m : ℝ) (θ : ℝ≥0) (hθ : θ ≠ 0)
    {K η : ℝ} (D : ℕ) (hK : 1 ≤ K) (hη : 0 < η)
    (hlower : (θ : ℝ)⁻¹ ≤ K) (hupper : (θ : ℝ) ≤ K)
    (hD : (15 / 16 : ℝ) * K * ((θ : ℝ) - 1) ^ 2 + m ^ 2 / 2 +
      6 * K * Real.log (1 / η) ≤ (D : ℝ) + 1) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D ∧
      (∫ x, gaussianPDFReal 0 1 x * (P.eval x - rootRatio m θ x) ^ 2) ≤ η ^ 2 := by
  obtain ⟨P, hdeg, herr⟩ := univariate_gaussian_approximation m θ hθ D hK hη hlower hupper hD
  refine ⟨P, hdeg, ?_⟩
  rw [HermiteGaussian.standardDensity.integral_toMeasure] at herr
  simpa only [HermiteGaussian.standardDensity, HermiteGaussian.phi, sub_sq_comm] using herr

end GMM.GaussianHermite

end

/-! ## LossGeometry -/
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace GMM.LossGeometry

variable {J N : Type*} [Fintype J] [Fintype N] [DecidableEq N]

/-- Flat coefficients of the unsmoothed PSD quadratic evaluation. -/
def quadraticCoefficients (h : J → ℝ) (v : J → N → ℝ) :
    EuclideanSpace ℝ (J × N × N) :=
  WithLp.toLp 2 (fun t => h t.1 * v t.1 t.2.1 * v t.1 t.2.2)

/-- Flat coefficients of the trace-weighted reference evaluation. -/
def traceCoefficients (h : J → ℝ) : EuclideanSpace ℝ (J × N × N) :=
  WithLp.toLp 2 (fun t => h t.1 * if t.2.1 = t.2.2 then 1 else 0)

def envelopeSum (h : J → ℝ) (v : J → N → ℝ) : ℝ :=
  ∑ j, h j * ∑ a, v j a ^ 2

omit [DecidableEq N] in
theorem envelopeSum_nonneg (h : J → ℝ) (v : J → N → ℝ) (hh : ∀ j, 0 ≤ h j) :
    0 ≤ envelopeSum h v :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hh j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq N] in
theorem sum_outer_squares (h : ℝ) (v : N → ℝ) :
    (∑ a, ∑ b, (h * v a * v b) ^ 2) = (h * ∑ a, v a ^ 2) ^ 2 := by
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq N] in
theorem quadraticCoefficients_norm_sq (h : J → ℝ) (v : J → N → ℝ) :
    ‖quadraticCoefficients h v‖ ^ 2 = ∑ j, (h j * ∑ a, v j a ^ 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ t : J × N × N, (h t.1 * v t.1 t.2.1 * v t.1 t.2.2) ^ 2) = _
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => sum_outer_squares (h j) (v j)

omit [DecidableEq N] in
theorem quadraticCoefficients_norm_le (h : J → ℝ) (v : J → N → ℝ)
    (hh : ∀ j, 0 ≤ h j) : ‖quadraticCoefficients h v‖ ≤ envelopeSum h v := by
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun j => h j * ∑ a, v j a ^ 2)
    (fun j _ => mul_nonneg (hh j) (Finset.sum_nonneg fun a _ => sq_nonneg _))
  rw [← quadraticCoefficients_norm_sq h v] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (envelopeSum_nonneg h v hh)).mp hs

theorem traceCoefficients_norm_sq (h : J → ℝ) :
    ‖traceCoefficients (N := N) h‖ ^ 2 = (Fintype.card N : ℝ) * ∑ j, h j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ t : J × N × N, (h t.1 * if t.2.1 = t.2.2 then 1 else 0) ^ 2) = _
  simp only [Fintype.sum_prod_type]
  simp [Finset.mul_sum]

omit [DecidableEq N] in
theorem sum_reference_le_envelope (h : J → ℝ) (v : J → N → ℝ)
    (hh : ∀ j, 0 ≤ h j) (hv : ∀ j, 1 ≤ ∑ a, v j a ^ 2) :
    (∑ j, h j) ≤ envelopeSum h v := by
  apply Finset.sum_le_sum
  intro j _
  exact le_mul_of_one_le_right (hh j) (hv j)

theorem traceCoefficients_norm_le (h : J → ℝ) (v : J → N → ℝ)
    (hh : ∀ j, 0 ≤ h j) (hv : ∀ j, 1 ≤ ∑ a, v j a ^ 2) :
    ‖traceCoefficients (N := N) h‖ ≤ Real.sqrt (Fintype.card N) * envelopeSum h v := by
  have he := envelopeSum_nonneg h v hh
  have hh0 : 0 ≤ ∑ j, h j := Finset.sum_nonneg fun j _ => hh j
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := h) (fun j _ => hh j)
  have hp := sum_reference_le_envelope h v hh hv
  have hsq : (∑ j, h j ^ 2) ≤ envelopeSum h v ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (Fintype.card N) : (0 : ℝ) ≤ _)
  rw [← traceCoefficients_norm_sq h] at hmul
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card N) : (0 : ℝ) ≤ _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) he)).mp
  nlinarith

/-- Coefficients of the fitted density's parameter-dependent part. -/
def coefficients (γ : ℝ) (h : J → ℝ) (v : J → N → ℝ) :
    EuclideanSpace ℝ (J × N × N) :=
  (1 - 2 * γ) • quadraticCoefficients h v + γ • traceCoefficients h

/-- The exact feature/envelope bound yielding the manuscript's G. -/
theorem coefficients_norm_le [Nonempty J] [Nonempty N]
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (h : J → ℝ) (v : J → N → ℝ)
    (hh : ∀ j, 0 ≤ h j) (hv : ∀ j, 1 ≤ ∑ a, v j a ^ 2) :
    ‖coefficients γ h v‖ ≤
      Real.sqrt ((Fintype.card J : ℝ) * Fintype.card N) * envelopeSum h v := by
  have hJ : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hN : (1 : ℝ) ≤ Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
  have hM : (1 : ℝ) ≤ (Fintype.card J : ℝ) * Fintype.card N := by nlinarith
  have hs1 : 1 ≤ Real.sqrt ((Fintype.card J : ℝ) * Fintype.card N) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hM)
  have hsN : Real.sqrt (Fintype.card N) ≤
      Real.sqrt ((Fintype.card J : ℝ) * Fintype.card N) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have he := envelopeSum_nonneg h v hh
  have hγ0 : 0 ≤ 1 - 2 * γ := by linarith
  calc
    ‖coefficients γ h v‖ ≤ (1 - 2 * γ) * ‖quadraticCoefficients h v‖ +
        γ * ‖traceCoefficients (N := N) h‖ := by
      simpa only [coefficients, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hγ0, abs_of_nonneg hγ] using
        norm_add_le ((1 - 2 * γ) • quadraticCoefficients h v) (γ • traceCoefficients h)
    _ ≤ (1 - 2 * γ) * envelopeSum h v + γ * (Real.sqrt (Fintype.card N) * envelopeSum h v) :=
      add_le_add (mul_le_mul_of_nonneg_left (quadraticCoefficients_norm_le h v hh) hγ0)
        (mul_le_mul_of_nonneg_left (traceCoefficients_norm_le h v hh hv) hγ)
    _ ≤ _ := by
      have hq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 he) hγ0
      have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsN he) hγ
      have hn := mul_nonneg hγ (mul_nonneg (Real.sqrt_nonneg
        ((Fintype.card J : ℝ) * Fintype.card N)) he)
      nlinarith

/-- A scalar logarithm estimate valid on any fixed positive floor. -/
theorem abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have ha0 : 0 < a := hc.trans_le ha
  have hb0 : 0 < b := hc.trans_le hb
  have upper {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hb : c ≤ b) :
      Real.log a - Real.log b ≤ |a - b| / c := by
    calc
      Real.log a - Real.log b = Real.log (a / b) :=
        (Real.log_div ha0.ne' hb0.ne').symm
      _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      _ = (a - b) / b := by field_simp
      _ ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
      _ ≤ |a - b| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hb
  have h1 := upper ha0 hb0 hb
  have h2 := upper hb0 ha0 ha
  rw [abs_sub_comm b a] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end GMM.LossGeometry

end

/-! ## Concentration -/
/-!
# Finite-net concentration for bounded losses

The probability bounds here follow from independent bounded random variables
via mathlib's Hoeffding lemma; a uniform-deviation event is not an input.
The finite-family bound has exponent `-2 n t² / (b-a)²`.
The deterministic net extension loses `2 G τ`, accounting separately for
population and empirical risks.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace GMM.Concentration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The empirical average of a finite family of random losses. -/
def empiricalMean {n : ℕ} (Y : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, Y i ω) / n

/-- The average of the individual population means; identical laws are not needed. -/
def populationMean {n : ℕ} (Y : Fin n → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∑ i, ∫ ω, Y i ω ∂μ) / n

theorem empiricalMean_sub_populationMean {n : ℕ} (Y : Fin n → Ω → ℝ) (ω : Ω) :
    empiricalMean Y ω - populationMean Y μ =
      (∑ i, (Y i ω - ∫ u, Y i u ∂μ)) / n := by
  simp only [empiricalMean, populationMean, Finset.sum_sub_distrib, sub_div]

/-- A two-sided tail follows from the two one-sided sub-Gaussian bounds. -/
theorem measure_abs_ge_le [IsProbabilityMeasure μ] {Y : Ω → ℝ} {c : ℝ≥0}
    (hY : HasSubgaussianMGF Y c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |Y ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by
  have hsub : {ω | t ≤ |Y ω|} ⊆ {ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω} := by
    intro ω hω
    by_cases hy : 0 ≤ Y ω
    · exact Or.inl (by simpa only [Set.mem_ofPred_eq, abs_of_nonneg hy] using hω)
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq, abs_of_neg (lt_of_not_ge hy)] using hω)
  have hneg := hY.neg.measure_ge_le ht
  change μ.real {ω | t ≤ -Y ω} ≤ _ at hneg
  calc
    μ.real {ω | t ≤ |Y ω|} ≤
        μ.real ({ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ Y ω} + μ.real {ω | t ≤ -Y ω} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by
      linarith [hY.measure_ge_le ht]

/-- Hoeffding's two-sided empirical-average inequality, with the exact interval-width constant. -/
theorem hoeffding_empiricalMean [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (Y : Fin n → Ω → ℝ) (hindep : iIndepFun Y μ)
    (hmeas : ∀ i, AEMeasurable (Y i) μ)
    {a b : ℝ} (hab : a < b)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |empiricalMean Y ω - populationMean Y μ|} ≤
      2 * Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) := by
  let Z : Fin n → Ω → ℝ := fun i ω => Y i ω - ∫ u, Y i u ∂μ
  let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hZ : iIndepFun Z μ := by
    exact hindep.comp (fun i x => x - ∫ u, Y i u ∂μ)
      (fun _ => measurable_id.sub_const _)
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Z i) c μ :=
    fun i _ => hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hZ hsub
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htail := measure_abs_ge_le hsum (mul_nonneg hnR.le ht)
  have hevent : {ω | t ≤ |empiricalMean Y ω - populationMean Y μ|} =
      {ω | (n : ℝ) * t ≤ |∑ i, Z i ω|} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, empiricalMean_sub_populationMean,
      abs_div, abs_of_pos hnR]
    exact (le_div_iff₀ hnR).trans (by rw [mul_comm])
  rw [hevent]
  convert htail using 1
  simp only [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 2
  simp only [c, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs]
  rw [div_pow, sq_abs]
  field_simp

/-- Union bound over an actual finite class of independent bounded losses. -/
theorem finite_uniform_hoeffding [IsProbabilityMeasure μ]
    {Θ : Type*} [Fintype Θ] {n : ℕ} (hn : 0 < n)
    (Y : Θ → Fin n → Ω → ℝ)
    (hindep : ∀ θ, iIndepFun (Y θ) μ)
    (hmeas : ∀ θ i, AEMeasurable (Y θ i) μ)
    {a b : ℝ} (hab : a < b)
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, Y θ i ω ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ θ, t ≤ |empiricalMean (Y θ) ω - populationMean (Y θ) μ|} ≤
      2 * Fintype.card Θ * Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) := by
  classical
  have hevent : {ω | ∃ θ, t ≤ |empiricalMean (Y θ) ω - populationMean (Y θ) μ|} =
      ⋃ θ, {ω | t ≤ |empiricalMean (Y θ) ω - populationMean (Y θ) μ|} := by
    ext ω
    simp
  rw [hevent]
  calc
    _ ≤ ∑ θ, μ.real {ω | t ≤ |empiricalMean (Y θ) ω - populationMean (Y θ) μ|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _θ : Θ, 2 * Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) := by
      apply Finset.sum_le_sum
      intro θ _
      exact hoeffding_empiricalMean hn (Y θ) (hindep θ) (hmeas θ) hab (hbound θ) ht
    _ = _ := by simp [mul_assoc, mul_left_comm, mul_comm]

/-- Finite averaging preserves a uniform absolute-difference bound. -/
theorem abs_average_sub_average_le {n : ℕ} (hn : 0 < n)
    {f g : Fin n → ℝ} {c : ℝ} (h : ∀ i, |f i - g i| ≤ c) :
    |(∑ i, f i) / n - (∑ i, g i) / n| ≤ c := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hnR]
  apply (div_le_iff₀ hnR).mpr
  calc
    |∑ i, (f i - g i)| ≤ ∑ i, |f i - g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = c * n := by simp [mul_comm]

omit [MeasurableSpace Ω] in
/-- A pointwise loss bound passes to the empirical averages. -/
theorem empiricalMean_close {n : ℕ} (hn : 0 < n)
    {Y Z : Fin n → Ω → ℝ} {c : ℝ} {ω : Ω}
    (h : ∀ i, |Y i ω - Z i ω| ≤ c) :
    |empiricalMean Y ω - empiricalMean Z ω| ≤ c :=
  abs_average_sub_average_le hn h

/-- An almost-sure loss bound passes to the population averages. -/
theorem populationMean_close [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {Y Z : Fin n → Ω → ℝ} (hY : ∀ i, Integrable (Y i) μ)
    (hZ : ∀ i, Integrable (Z i) μ) {c : ℝ}
    (h : ∀ i, ∀ᵐ ω ∂μ, |Y i ω - Z i ω| ≤ c) :
    |populationMean Y μ - populationMean Z μ| ≤ c := by
  apply abs_average_sub_average_le hn
  intro i
  rw [← integral_sub (hY i) (hZ i)]
  calc
    |∫ ω, Y i ω - Z i ω ∂μ| ≤ ∫ ω, |Y i ω - Z i ω| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ω, c ∂μ := integral_mono_ae ((hY i).sub (hZ i)).abs (integrable_const c) (h i)
    _ = c := by simp

/-- Two Lipschitz approximation errors extend a deviation bound from a finite net. -/
theorem deviation_le_of_net {Θ K : Type*} (L Lhat : Θ → ℝ) (S : Set Θ)
    (net : K → Θ) {t e : ℝ}
    (hcover : ∀ θ ∈ S, ∃ k, |Lhat θ - Lhat (net k)| ≤ e ∧ |L θ - L (net k)| ≤ e)
    (hnet : ∀ k, |Lhat (net k) - L (net k)| ≤ t) :
    ∀ θ ∈ S, |Lhat θ - L θ| ≤ t + 2 * e := by
  intro θ hθ
  obtain ⟨k, hh, hl⟩ := hcover θ hθ
  calc
    |Lhat θ - L θ| =
        |(Lhat θ - Lhat (net k)) + (Lhat (net k) - L (net k)) + (L (net k) - L θ)| := by
      congr 1
      ring
    _ ≤ |Lhat θ - Lhat (net k)| + |Lhat (net k) - L (net k)| + |L (net k) - L θ| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ t + 2 * e := by rw [abs_sub_comm (L (net k))]; linarith [hnet k]

/-- A metric net and pointwise Lipschitz losses supply both risk-approximation errors. -/
theorem risk_cover_of_lipschitz [IsProbabilityMeasure μ]
    {Θ K : Type*} [PseudoMetricSpace Θ] {n : ℕ} (hn : 0 < n)
    (Y : Θ → Fin n → Ω → ℝ) (S : Set Θ) (net : K → Θ)
    (hnet : ∀ k, net k ∈ S) {G τ : ℝ} (hG : 0 ≤ G)
    (hcover : ∀ θ ∈ S, ∃ k, dist θ (net k) ≤ τ)
    (hint : ∀ θ ∈ S, ∀ i, Integrable (Y θ i) μ)
    (hlip : ∀ θ ∈ S, ∀ φ ∈ S, ∀ i ω,
      |Y θ i ω - Y φ i ω| ≤ G * dist θ φ) (ω : Ω) :
    ∀ θ ∈ S, ∃ k,
      |empiricalMean (Y θ) ω - empiricalMean (Y (net k)) ω| ≤ G * τ ∧
      |populationMean (Y θ) μ - populationMean (Y (net k)) μ| ≤ G * τ := by
  intro θ hθ
  obtain ⟨k, hk⟩ := hcover θ hθ
  have hclose : ∀ i u, |Y θ i u - Y (net k) i u| ≤ G * τ :=
    fun i u => (hlip θ hθ (net k) (hnet k) i u).trans (mul_le_mul_of_nonneg_left hk hG)
  refine ⟨k, empiricalMean_close hn (fun i => hclose i ω), ?_⟩
  exact populationMean_close hn (hint θ hθ) (hint (net k) (hnet k))
    (fun i => ae_of_all _ (hclose i))

/-- Uniform concentration for a possibly infinite Lipschitz loss class with a finite net.

The event on the left may be an arbitrary union. The inequality bounds its outer
probability, so no unjustified measurability assumption on an uncountable supremum
is needed. In particular it also applies whenever the uniform-deviation event is
measurable.
-/
theorem uniform_hoeffding_of_net [IsProbabilityMeasure μ]
    {Θ K : Type*} [PseudoMetricSpace Θ] [Fintype K]
    {n : ℕ} (hn : 0 < n) (Y : Θ → Fin n → Ω → ℝ)
    (S : Set Θ) (net : K → Θ) (hnet : ∀ k, net k ∈ S)
    (hindep : ∀ θ ∈ S, iIndepFun (Y θ) μ)
    (hmeas : ∀ θ ∈ S, ∀ i, AEMeasurable (Y θ i) μ)
    {a b : ℝ} (hab : a < b)
    (hbound : ∀ θ ∈ S, ∀ i, ∀ᵐ ω ∂μ, Y θ i ω ∈ Set.Icc a b)
    {G τ t : ℝ} (hG : 0 ≤ G) (ht : 0 ≤ t)
    (hcover : ∀ θ ∈ S, ∃ k, dist θ (net k) ≤ τ)
    (hlip : ∀ θ ∈ S, ∀ φ ∈ S, ∀ i ω,
      |Y θ i ω - Y φ i ω| ≤ G * dist θ φ) :
    μ.real {ω | ∃ θ ∈ S,
      t + 2 * G * τ < |empiricalMean (Y θ) ω - populationMean (Y θ) μ|} ≤
        2 * Fintype.card K * Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) := by
  have hint : ∀ θ ∈ S, ∀ i, Integrable (Y θ i) μ :=
    fun θ hθ i => Integrable.of_mem_Icc a b (hmeas θ hθ i) (hbound θ hθ i)
  have hsub : {ω | ∃ θ ∈ S,
      t + 2 * G * τ < |empiricalMean (Y θ) ω - populationMean (Y θ) μ|} ⊆
      {ω | ∃ k, t ≤ |empiricalMean (Y (net k)) ω - populationMean (Y (net k)) μ|} := by
    intro ω hω
    by_contra hbad
    have hbad' : ∀ k, |empiricalMean (Y (net k)) ω - populationMean (Y (net k)) μ| < t := by
      simpa only [Set.mem_ofPred_eq, not_exists, not_le] using hbad
    have hsmall := deviation_le_of_net (fun θ => populationMean (Y θ) μ)
      (fun θ => empiricalMean (Y θ) ω) S net
      (risk_cover_of_lipschitz hn Y S net hnet hG hcover hint hlip ω)
      (fun k => (hbad' k).le)
    obtain ⟨θ, hθ, hθbad⟩ := hω
    have := hsmall θ hθ
    linarith
  exact (measureReal_mono hsub).trans (finite_uniform_hoeffding hn
    (fun k => Y (net k)) (fun k => hindep (net k) (hnet k))
    (fun k => hmeas (net k) (hnet k)) hab (fun k => hbound (net k) (hnet k)) ht)

/-- Exact scalar conversion from a logarithmic class-size bound to failure probability `δ`. -/
theorem failure_le_delta_of_log_card {M n : ℕ} (hM : 0 < M)
    {B ζ δ C : ℝ} (hB : 0 < B) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hcard : Real.log M ≤ C)
    (hsample : (2 * B ^ 2 / ζ ^ 2) * (C + Real.log (2 / δ)) ≤ n) :
    2 * M * Real.exp (-(n : ℝ) * ζ ^ 2 / (2 * B ^ 2)) ≤ δ := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hs : C + Real.log (2 / δ) ≤ (n : ℝ) * ζ ^ 2 / (2 * B ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsample
      (show 0 ≤ ζ ^ 2 / (2 * B ^ 2) by positivity)
    convert hmul using 1 <;> field_simp
  have hlog : Real.log (2 * (M : ℝ) / δ) ≤ (n : ℝ) * ζ ^ 2 / (2 * B ^ 2) := by
    rw [Real.log_div (by positivity : 2 * (M : ℝ) ≠ 0) hδ.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hMR.ne']
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hδ.ne'] at hs
    linarith
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hlog)
  rw [Real.exp_neg (Real.log (2 * (M : ℝ) / δ)),
    Real.exp_log (by positivity : 0 < 2 * (M : ℝ) / δ)] at hexp
  have hprod := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * (M : ℝ) by positivity)
  convert hprod using 1 <;> field_simp

/-- The paper's net radius and Hoeffding allocation give failure probability at most `δ`.

The remaining geometric input is the cardinality of an actual internal net;
all stochastic steps and the sample-size arithmetic are proved here.
-/
theorem uniform_hoeffding_paper [IsProbabilityMeasure μ]
    {Θ K : Type*} [PseudoMetricSpace Θ] [Fintype K] [Nonempty K]
    {n : ℕ} (hn : 0 < n) (Y : Θ → Fin n → Ω → ℝ)
    (S : Set Θ) (net : K → Θ) (hnet : ∀ k, net k ∈ S)
    (hindep : ∀ θ ∈ S, iIndepFun (Y θ) μ)
    (hmeas : ∀ θ ∈ S, ∀ i, AEMeasurable (Y θ i) μ)
    {a b : ℝ} (hab : a < b)
    (hbound : ∀ θ ∈ S, ∀ i, ∀ᵐ ω ∂μ, Y θ i ω ∈ Set.Icc a b)
    {G ζ δ C : ℝ} (hG : 0 < G) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hcover : ∀ θ ∈ S, ∃ k, dist θ (net k) ≤ ζ / (4 * G))
    (hlip : ∀ θ ∈ S, ∀ φ ∈ S, ∀ i ω,
      |Y θ i ω - Y φ i ω| ≤ G * dist θ φ)
    (hcard : Real.log (Fintype.card K) ≤ C)
    (hsample : (2 * (b - a) ^ 2 / ζ ^ 2) * (C + Real.log (2 / δ)) ≤ n) :
    μ.real {ω | ∃ θ ∈ S,
      ζ < |empiricalMean (Y θ) ω - populationMean (Y θ) μ|} ≤ δ := by
  have h := uniform_hoeffding_of_net hn Y S net hnet hindep hmeas hab hbound
    hG.le (show 0 ≤ ζ / 2 by positivity) hcover hlip
  have heq : ζ / 2 + 2 * G * (ζ / (4 * G)) = ζ := by field_simp; ring
  rw [heq] at h
  have hexp : -2 * (n : ℝ) * (ζ / 2) ^ 2 / (b - a) ^ 2 =
      -(n : ℝ) * ζ ^ 2 / (2 * (b - a) ^ 2) := by field_simp
  rw [hexp] at h
  exact h.trans (failure_le_delta_of_log_card Fintype.card_pos (sub_pos.mpr hab)
    hζ hδ hcard hsample)

section Sampling

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Measurable losses of independent samples are independent, including almost-measurable losses. -/
theorem independent_losses {n : ℕ} (sample : Fin n → Ω → X)
    (hindep : iIndepFun sample μ)
    (hmeas : ∀ i, AEMeasurable (sample i) μ)
    (hlaw : ∀ i, μ.map (sample i) = ν)
    (loss : X → ℝ) (hloss : AEMeasurable loss ν) :
    iIndepFun (fun i ω => loss (sample i ω)) μ := by
  apply hindep.comp₀ (fun _ => loss) hmeas
  intro i
  rw [hlaw i]
  exact hloss

/-- Identically distributed samples make the averaged population mean the usual risk integral. -/
theorem populationMean_comp_eq_integral {n : ℕ} (hn : 0 < n)
    (sample : Fin n → Ω → X) (hmeas : ∀ i, AEMeasurable (sample i) μ)
    (hlaw : ∀ i, μ.map (sample i) = ν)
    (loss : X → ℝ) (hloss : AEMeasurable loss ν) :
    populationMean (fun i ω => loss (sample i ω)) μ = ∫ x, loss x ∂ν := by
  have hi (i : Fin n) : (∫ ω, loss (sample i ω) ∂μ) = ∫ x, loss x ∂ν := by
    have hm : AEStronglyMeasurable loss (μ.map (sample i)) := by
      rw [hlaw i]
      exact hloss.aestronglyMeasurable
    rw [← integral_map (hmeas i) hm, hlaw i]
  simp only [populationMean, hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

end Sampling

end GMM.Concentration

end

/-! ## Covering -/
/-!
# Finite-dimensional nets for the PSD parameter class

The net cardinality is proved by disjoint-ball volume comparison. The centers
belong to the parameter set itself. The ambient dimension is the full number
of matrix entries, so symmetry is not used to claim an unjustified smaller
dimension.
-/

noncomputable section

open MeasureTheory Metric Set Module
open scoped BigOperators NNReal ENNReal Function

namespace GMM.Covering

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The volume argument for a separated finite subset of the unit ball. -/
theorem card_le_of_separated_unitBall (s : Finset E)
    (hs : ∀ x ∈ s, ‖x‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → τ ≤ ‖x - y‖) :
    (s.card : ℝ) ≤ (1 + 2 / τ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := τ / 2
  let ρ : ℝ := 1 + τ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let U := ⋃ x ∈ s, ball (x : E) δ
  have hdisj : Set.Pairwise (s : Set E) (Disjoint on fun x => ball (x : E) δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := hsep x hx y hy hxy
    dsimp [δ]
    linarith
  have hU : U ⊆ ball (0 : E) ρ := by
    refine iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    rw [dist_zero_right]
    dsimp [δ, ρ]
    linarith [hs x hx]
  have hvol :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ U := by
        dsimp [U]
        rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) ρ) := measure_mono hU
      _ = _ := μ.addHaar_ball_of_pos _ hρ
  have hvol' : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).mp hvol
  have hreal : (s.card : ℝ) * δ ^ finrank ℝ E ≤ ρ ^ finrank ℝ E := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using
      ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hvol'
  calc
    (s.card : ℝ) ≤ ρ ^ finrank ℝ E / δ ^ finrank ℝ E :=
      (le_div_iff₀ (pow_pos hδ _)).mpr hreal
    _ = (ρ / δ) ^ finrank ℝ E := (div_pow _ _ _).symm
    _ = (1 + 2 / τ) ^ finrank ℝ E := by
      congr 1
      dsimp [ρ, δ]
      field_simp
      ring

/-- Every subset of a finite-dimensional unit ball has an internal finite net
with the usual `(1 + 2/τ)^dimension` cardinality bound. -/
theorem exists_unitBall_net (S : Set E) (hS : ∀ x ∈ S, ‖x‖ ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ s : Finset E,
      (∀ x ∈ s, x ∈ S) ∧
      (∀ x ∈ S, ∃ y ∈ s, dist x y ≤ τ) ∧
      (s.card : ℝ) ≤ (1 + 2 / τ) ^ finrank ℝ E := by
  classical
  let ε : ℝ≥0 := ⟨τ, hτ.le⟩
  have htot : TotallyBounded S := (isCompact_closedBall (0 : E) 1).totallyBounded.subset
    (fun x hx => by simpa only [mem_closedBall, dist_zero_right] using hS x hx)
  obtain ⟨D, _hDS, hDfinite, hDcover⟩ :=
    exists_finite_isCover_of_totallyBounded (ε := ε / 2) (by
      apply ne_of_gt
      exact div_pos (show 0 < ε from hτ) (by norm_num)) htot
  have hpackBound : packingNumber ε S ≤ D.encard := by
    calc
      packingNumber ε S = packingNumber (2 * (ε / 2)) S := by congr 1; field_simp
      _ ≤ externalCoveringNumber (ε / 2) S :=
        packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ D.encard := hDcover.externalCoveringNumber_le_encard
  have hpack : packingNumber ε S ≠ ⊤ := (hpackBound.trans_lt hDfinite.encard_lt_top).ne
  let C : Set E := maximalSeparatedSet ε S
  have hCfinite : C.Finite := encard_ne_top_iff.mp (by
    dsimp [C]
    rw [encard_maximalSeparatedSet hpack]
    exact hpack)
  have hCS : C ⊆ S := maximalSeparatedSet_subset
  have hcover : ∀ x ∈ S, ∃ y ∈ C, dist x y ≤ τ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hpack hx
    refine ⟨y, hy, ?_⟩
    change edist x y ≤ (ε : ℝ≥0∞) at hxy
    rw [edist_le_coe] at hxy
    exact_mod_cast hxy
  have hsep : ∀ x ∈ hCfinite.toFinset, ∀ y ∈ hCfinite.toFinset,
      x ≠ y → τ ≤ ‖x - y‖ := by
    intro x hx y hy hxy
    have hxC : x ∈ C := by simpa using hx
    have hyC : y ∈ C := by simpa using hy
    have hdist := isSeparated_maximalSeparatedSet (ε := ε) (A := S) hxC hyC hxy
    change (ε : ℝ≥0∞) < edist x y at hdist
    rw [edist_nndist, ENNReal.coe_lt_coe] at hdist
    have hdist' : τ < dist x y := by exact_mod_cast hdist
    exact (dist_eq_norm x y ▸ hdist').le
  refine ⟨hCfinite.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact hCS (by simpa using hx)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    exact ⟨y, by simpa using hy, hxy⟩
  · exact card_le_of_separated_unitBall _
      (fun x hx => hS x (hCS (by simpa using hx))) hτ hsep

end NormedSpace

end GMM.Covering

end

/-! ## ParameterGeometry -/
/-!
# Euclidean geometry of the feasible PSD parameters

The coordinates are all `J N²` real block entries. Positivity and total trace
one imply that their Euclidean norm is at most one. Pulling back the ambient
metric provides the Frobenius metric on feasible block families. The internal
net and its cardinality follow from `GMM.Covering`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace GMM.ParameterGeometry

variable {J N : Type*} [Fintype J] [Fintype N]

/-- Uniform identity blocks give an explicit feasible parameter whenever both index sets are nonempty. -/
def uniformFeasible [Nonempty J] [Nonempty N] : Feasible J N := by
  classical
  let c : ℝ := ((Fintype.card J : ℝ) * (Fintype.card N : ℝ))⁻¹
  refine ⟨fun _ => c • (1 : Matrix N N ℝ),
    fun _ => Matrix.PosSemidef.one.smul (show 0 ≤ c by dsimp [c]; positivity), ?_⟩
  simp only [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  dsimp [c]
  have hJ : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

instance instNonemptyFeasible [Nonempty J] [Nonempty N] : Nonempty (Feasible J N) :=
  ⟨uniformFeasible⟩

open scoped MatrixOrder in
/-- Every real PSD matrix satisfies the two-coordinate Cauchy--Schwarz inequality. -/
theorem entry_sq_le_diag_mul {A : Matrix N N ℝ} (hA : A.PosSemidef) (a b : N) :
    (A a b) ^ 2 ≤ A a a * A b b := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, ← pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => B k a) (fun k => B k b)

/-- The squared Frobenius norm of one PSD block is at most its squared trace. -/
theorem sum_entry_sq_le_trace_sq {A : Matrix N N ℝ} (hA : A.PosSemidef) :
    (∑ a, ∑ b, (A a b) ^ 2) ≤ A.trace ^ 2 := by
  calc
    (∑ a, ∑ b, (A a b) ^ 2) ≤ ∑ a, ∑ b, A a a * A b b := by
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        entry_sq_le_diag_mul hA a b
    _ = A.trace ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, pow_two, Finset.sum_mul_sum]

/-- The manuscript's full real parameter vector. -/
def parameter (A : Feasible J N) : EuclideanSpace ℝ (J × N × N) :=
  WithLp.toLp 2 (fun t => A.block t.1 t.2.1 t.2.2)

@[simp]
theorem parameter_apply (A : Feasible J N) (j : J) (a b : N) :
    parameter A (j, a, b) = A.block j a b := rfl

theorem parameter_injective : Function.Injective (parameter (J := J) (N := N)) := by
  intro A B h
  have hb : A.block = B.block := by
    funext j a b
    exact congrArg (fun x : EuclideanSpace ℝ (J × N × N) => x (j, a, b)) h
  cases A
  cases B
  cases hb
  rfl

/-- The actual feasible parameter vector lies in the ambient Euclidean unit ball. -/
theorem parameter_norm_le_one (A : Feasible J N) : ‖parameter A‖ ≤ 1 := by
  have hs : ‖parameter A‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ t : J × N × N, (A.block t.1 t.2.1 t.2.2) ^ 2) ≤ 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    calc
      (∑ j, ∑ a, ∑ b, (A.block j a b) ^ 2) ≤ ∑ j, (A.block j).trace ^ 2 :=
        Finset.sum_le_sum fun j _ => sum_entry_sq_le_trace_sq (A.psd j)
      _ ≤ (∑ j, (A.block j).trace) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => (A.psd j).trace_nonneg
      _ = 1 := by rw [A.total_trace]; norm_num
  nlinarith [norm_nonneg (parameter A)]

/-- Frobenius distance on feasible block families, induced by their parameter vectors. -/
instance instMetricSpaceFeasible : MetricSpace (Feasible J N) :=
  MetricSpace.induced parameter parameter_injective inferInstance

theorem dist_eq_parameter_dist (A B : Feasible J N) :
    dist A B = dist (parameter A) (parameter B) := rfl

theorem dist_eq_norm_parameter (A B : Feasible J N) :
    dist A B = ‖parameter A - parameter B‖ := by
  rw [dist_eq_parameter_dist, dist_eq_norm]

/-- The full ambient dimension, without exploiting symmetry to reduce it. -/
theorem parameter_finrank :
    Module.finrank ℝ (EuclideanSpace ℝ (J × N × N)) =
      Fintype.card J * (Fintype.card N) ^ 2 := by
  simp [finrank_euclideanSpace, Fintype.card_prod, pow_two]

/-- An actual internal finite net for all feasible PSD families. -/
theorem exists_feasible_net {τ : ℝ} (hτ : 0 < τ) :
    ∃ s : Finset (Feasible J N),
      (∀ A : Feasible J N, ∃ B ∈ s, dist A B ≤ τ) ∧
      (s.card : ℝ) ≤ (1 + 2 / τ) ^ (Fintype.card J * (Fintype.card N) ^ 2) := by
  classical
  obtain ⟨s, hs, hcover, hcard⟩ := Covering.exists_unitBall_net
    (Set.range (parameter (J := J) (N := N)))
    (by rintro _ ⟨A, rfl⟩; exact parameter_norm_le_one A) hτ
  let t := s.preimage parameter parameter_injective.injOn
  refine ⟨t, ?_, ?_⟩
  · intro A
    obtain ⟨y, hy, hdist⟩ := hcover (parameter A) ⟨A, rfl⟩
    obtain ⟨B, rfl⟩ := hs y hy
    exact ⟨B, Finset.mem_preimage.mpr hy, hdist⟩
  · have hcard' : t.card ≤ s.card := by
      dsimp [t]
      rw [Finset.card_preimage]
      exact Finset.card_filter_le _ _
    rw [parameter_finrank] at hcard
    exact (Nat.cast_le.mpr hcard').trans hcard

/-- A nonempty feasible class has a nonempty internal net with the logarithmic size bound. -/
theorem exists_feasible_net_log_bound [Nonempty (Feasible J N)] {τ : ℝ} (hτ : 0 < τ) :
    ∃ s : Finset (Feasible J N), s.Nonempty ∧
      (∀ A : Feasible J N, ∃ B ∈ s, dist A B ≤ τ) ∧
      Real.log s.card ≤
        (Fintype.card J : ℝ) * (Fintype.card N : ℝ) ^ 2 * Real.log (1 + 2 / τ) := by
  obtain ⟨s, hcover, hcard⟩ := exists_feasible_net (J := J) (N := N) hτ
  obtain ⟨B, hB, _⟩ := hcover (Classical.choice inferInstance)
  have hsne : s.Nonempty := ⟨B, hB⟩
  refine ⟨s, hsne, hcover, ?_⟩
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hsne.card_pos) hcard
  simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_pow] using hlog

/-- The paper's actual `J N²` net and sample-size bound yield uniform concentration
over every feasible PSD parameter. No net/cardinality hypothesis remains. -/
theorem feasible_uniform_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Nonempty (Feasible J N)]
    {n : ℕ} (hn : 0 < n) (Y : Feasible J N → Fin n → Ω → ℝ)
    (hindep : ∀ A, iIndepFun (Y A) μ)
    (hmeas : ∀ A i, AEMeasurable (Y A i) μ)
    {a b : ℝ} (hab : a < b)
    (hbound : ∀ A i, ∀ᵐ ω ∂μ, Y A i ω ∈ Set.Icc a b)
    {G ζ δ : ℝ} (hG : 0 < G) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hlip : ∀ A B i ω, |Y A i ω - Y B i ω| ≤ G * dist A B)
    (hsample : (2 * (b - a) ^ 2 / ζ ^ 2) *
      ((Fintype.card J : ℝ) * (Fintype.card N : ℝ) ^ 2 *
        Real.log (1 + 8 * G / ζ) + Real.log (2 / δ)) ≤ n) :
    μ.real {ω | ∃ A : Feasible J N,
      ζ < |Concentration.empiricalMean (Y A) ω - Concentration.populationMean (Y A) μ|} ≤ δ := by
  obtain ⟨s, hsne, hcover, hcard⟩ :=
    exists_feasible_net_log_bound (J := J) (N := N)
      (show 0 < ζ / (4 * G) by positivity)
  let : Nonempty s := hsne.coe_sort
  have hτeq : 1 + 2 / (ζ / (4 * G)) = 1 + 8 * G / ζ := by field_simp; ring
  have hcard' : Real.log (Fintype.card s) ≤
      (Fintype.card J : ℝ) * (Fintype.card N : ℝ) ^ 2 * Real.log (1 + 8 * G / ζ) := by
    simpa only [Fintype.card_coe, hτeq] using hcard
  have h := Concentration.uniform_hoeffding_paper hn Y Set.univ
    (fun k : s => (k : Feasible J N)) (fun _ => Set.mem_univ _)
    (fun A _ => hindep A) (fun A _ => hmeas A) hab (fun A _ => hbound A)
    hG hζ hδ
    (fun A _ => by
      obtain ⟨B, hB, hdist⟩ := hcover A
      exact ⟨⟨B, hB⟩, hdist⟩)
    (fun A _ B _ => hlip A B) hcard' hsample
  simpa only [Set.mem_univ, exists_prop, true_and] using h

/-- The same theorem for genuine i.i.d. samples and population-risk integrals. -/
theorem feasible_uniform_hoeffding_iid {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} [IsProbabilityMeasure μ] [Nonempty (Feasible J N)]
    {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → X)
    (hindep : iIndepFun sample μ) (hmeas : ∀ i, AEMeasurable (sample i) μ)
    (hlaw : ∀ i, μ.map (sample i) = ν)
    (loss : Feasible J N → X → ℝ) (hloss : ∀ A, AEMeasurable (loss A) ν)
    {a b : ℝ} (hab : a < b)
    (hbound : ∀ A, ∀ᵐ x ∂ν, loss A x ∈ Set.Icc a b)
    {G ζ δ : ℝ} (hG : 0 < G) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hlip : ∀ A B x, |loss A x - loss B x| ≤ G * dist A B)
    (hsample : (2 * (b - a) ^ 2 / ζ ^ 2) *
      ((Fintype.card J : ℝ) * (Fintype.card N : ℝ) ^ 2 *
        Real.log (1 + 8 * G / ζ) + Real.log (2 / δ)) ≤ n) :
    μ.real {ω | ∃ A : Feasible J N,
      ζ < |Concentration.empiricalMean (fun i u => loss A (sample i u)) ω -
        ∫ x, loss A x ∂ν|} ≤ δ := by
  have hmeas' (A : Feasible J N) (i : Fin n) :
      AEMeasurable (fun ω => loss A (sample i ω)) μ := by
    apply AEMeasurable.comp_aemeasurable' _ (hmeas i)
    rw [hlaw i]
    exact hloss A
  have hbound' (A : Feasible J N) (i : Fin n) :
      ∀ᵐ ω ∂μ, loss A (sample i ω) ∈ Set.Icc a b := by
    apply ae_of_ae_map (p := fun x => loss A x ∈ Set.Icc a b) (hmeas i)
    rw [hlaw i]
    exact hbound A
  have h := feasible_uniform_hoeffding hn (fun A i ω => loss A (sample i ω))
    (fun A => Concentration.independent_losses sample hindep hmeas hlaw (loss A) (hloss A))
    hmeas' hab hbound' hG hζ hδ (fun A B i ω => hlip A B (sample i ω)) hsample
  have hpop (A : Feasible J N) :
      Concentration.populationMean (fun i ω => loss A (sample i ω)) μ = ∫ x, loss A x ∂ν :=
    Concentration.populationMean_comp_eq_integral hn sample hmeas hlaw (loss A) (hloss A)
  simpa only [hpop] using h

end GMM.ParameterGeometry

end

/-! ## ModelLipschitz -/
noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators

namespace GMM.ModelLipschitz

variable {X J N : Type*} [MeasurableSpace X] [Fintype J] [Fintype N]
  [DecidableEq N] [Nonempty J] [Nonempty N] {μ : Measure X}

def size : ℝ := (Fintype.card J : ℝ) * Fintype.card N

def lipschitzConstant (γ : ℝ) : ℝ :=
  size (J := J) (N := N) * Real.sqrt (size (J := J) (N := N)) / γ

omit [DecidableEq N] in
theorem size_pos : 0 < size (J := J) (N := N) := by
  unfold size
  positivity

omit [DecidableEq N] in
theorem lipschitzConstant_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < lipschitzConstant (J := J) (N := N) γ :=
  div_pos (mul_pos size_pos (Real.sqrt_pos.mpr size_pos)) hγ

omit [DecidableEq N] [Nonempty J] [Nonempty N] in
theorem inner_quadraticCoefficients (A : Feasible J N) (h : J → ℝ) (v : J → N → ℝ) :
    inner ℝ (ParameterGeometry.parameter A) (LossGeometry.quadraticCoefficients h v) =
      ∑ j, h j * PSD.quadratic (A.block j) (v j) := by
  rw [PiLp.inner_apply]
  change (∑ t : J × N × N, (h t.1 * v t.1 t.2.1 * v t.1 t.2.2) *
    A.block t.1 t.2.1 t.2.2) = _
  simp only [Fintype.sum_prod_type, PSD.quadratic_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [Nonempty J] [Nonempty N] in
theorem inner_traceCoefficients (A : Feasible J N) (h : J → ℝ) :
    inner ℝ (ParameterGeometry.parameter A) (LossGeometry.traceCoefficients (N := N) h) =
      ∑ j, (A.block j).trace * h j := by
  rw [PiLp.inner_apply]
  change (∑ t : J × N × N, (h t.1 * if t.2.1 = t.2.2 then 1 else 0) *
    A.block t.1 t.2.1 t.2.2) = _
  simp [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Finset.mul_sum,
    mul_comm]

/-- Fitted density evaluation is an affine functional of the actual flat
PSD parameters. This identifies the coefficient vector exactly. -/
theorem fittedDensity_eq_inner (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (x : X) :
    R.fittedDensity A γ hγ hγ' x =
      inner ℝ (ParameterGeometry.parameter A)
        (LossGeometry.coefficients γ (fun j => R.reference j x) (fun j => R.feature j x)) +
          γ * R.envelopeDensity x := by
  simp only [LossGeometry.coefficients, inner_add_right, real_inner_smul_right,
    inner_quadraticCoefficients, inner_traceCoefficients]
  rfl

theorem fittedDensity_difference (R : OrthonormalReferences μ J N) (A B : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (x : X) :
    R.fittedDensity A γ hγ hγ' x - R.fittedDensity B γ hγ hγ' x =
      inner ℝ (ParameterGeometry.parameter A - ParameterGeometry.parameter B)
        (LossGeometry.coefficients γ (fun j => R.reference j x) (fun j => R.feature j x)) := by
  rw [fittedDensity_eq_inner, fittedDensity_eq_inner, inner_sub_left]
  ring

theorem fittedDensity_difference_bound (R : OrthonormalReferences μ J N) (A B : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (x : X) :
    |R.fittedDensity A γ hγ hγ' x - R.fittedDensity B γ hγ hγ' x| ≤
      ‖ParameterGeometry.parameter A - ParameterGeometry.parameter B‖ *
        (Real.sqrt (size (J := J) (N := N)) *
          (size (J := J) (N := N) * R.envelopeDensity x)) := by
  rw [fittedDensity_difference]
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := LossGeometry.coefficients_norm_le γ hγ hγ'
    (fun j => R.reference j x) (fun j => R.feature j x)
    (fun j => (R.reference j).nonneg x) (fun j => R.one_le_feature_sq_sum j x)
  change _ ≤ Real.sqrt (size (J := J) (N := N)) * _ at h
  rw [LossGeometry.envelopeSum, ← R.envelope_scaled x] at h
  exact h

/-- The manuscript's pointwise Lipschitz bound in the actual Frobenius metric.
Here `M sqrt M / γ` is exactly `M^(3/2)/γ` for `M=J*N>0`. -/
theorem modelLoss_lipschitz (R : OrthonormalReferences μ J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (A B : Feasible J N) (x : X) :
    |relativeLoss (R.fittedDensity A γ hγ.le hγ') R.envelopeDensity x -
      relativeLoss (R.fittedDensity B γ hγ.le hγ') R.envelopeDensity x| ≤
        lipschitzConstant (J := J) (N := N) γ * dist A B := by
  let a := R.fittedDensity A γ hγ.le hγ' x
  let b := R.fittedDensity B γ hγ.le hγ' x
  let e := R.envelopeDensity x
  have he : 0 < e := R.envelopeDensity_pos href x
  have ha : 0 < a := R.fittedDensity_pos A γ hγ hγ' href x
  have hb : 0 < b := R.fittedDensity_pos B γ hγ hγ' href x
  have hfa : γ * e ≤ a := by
    exact smooth_ge_floor (b := fun x => R.envelopeDensity x) hγ.le hγ'
      (R.rawDensity A).nonneg (R.referenceDensity A).nonneg x
  have hfb : γ * e ≤ b := by
    exact smooth_ge_floor (b := fun x => R.envelopeDensity x) hγ.le hγ'
      (R.rawDensity B).nonneg (R.referenceDensity B).nonneg x
  have hdiff := fittedDensity_difference_bound R A B γ hγ.le hγ' x
  change |a - b| ≤ _ at hdiff
  calc
    _ = |Real.log b - Real.log a| := by
      change |-Real.log (a / e) - -Real.log (b / e)| = _
      rw [Real.log_div ha.ne' he.ne', Real.log_div hb.ne' he.ne']
      congr 1
      ring
    _ ≤ |b - a| / (γ * e) := LossGeometry.abs_log_sub_log_le (mul_pos hγ he) hfb hfa
    _ = |a - b| / (γ * e) := by rw [abs_sub_comm b a]
    _ ≤ (‖ParameterGeometry.parameter A - ParameterGeometry.parameter B‖ *
        (Real.sqrt (size (J := J) (N := N)) * (size (J := J) (N := N) * e))) /
          (γ * e) := div_le_div_of_nonneg_right hdiff (mul_nonneg hγ.le he.le)
    _ = _ := by
      rw [ParameterGeometry.dist_eq_norm_parameter]
      dsimp [lipschitzConstant]
      field_simp

end GMM.ModelLipschitz

end

/-! ## EmpiricalGradient -/
noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators

namespace GMM.EmpiricalGradient

variable {X J N : Type*} [MeasurableSpace X] [Fintype J] [Fintype N]
  [DecidableEq N] [Nonempty J] [Nonempty N] {μ : Measure X}

def loss (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (A : Feasible J N) (x : X) : ℝ :=
  relativeLoss (R.fittedDensity A γ hγ hγ') R.envelopeDensity x

/-- The explicit gradient of one affine negative-log-density evaluation. -/
def sampleGradient (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (A : Feasible J N) (x : X) :
    EuclideanSpace ℝ (J × N × N) :=
  -(R.fittedDensity A γ hγ hγ' x)⁻¹ •
    LossGeometry.coefficients γ (fun j => R.reference j x) (fun j => R.feature j x)

/-- The supporting-hyperplane inequality is derived directly from log t≤t−1.
It proves the subgradient property without assuming convexity or differentiability. -/
theorem sample_support (R : OrthonormalReferences μ J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (A B : Feasible J N) (x : X) :
    loss R γ hγ.le hγ' A x - loss R γ hγ.le hγ' B x ≤
      inner ℝ (sampleGradient R γ hγ.le hγ' A x)
        (ParameterGeometry.parameter A - ParameterGeometry.parameter B) := by
  let a := R.fittedDensity A γ hγ.le hγ' x
  let b := R.fittedDensity B γ hγ.le hγ' x
  let e := R.envelopeDensity x
  have ha : 0 < a := R.fittedDensity_pos A γ hγ hγ' href x
  have hb : 0 < b := R.fittedDensity_pos B γ hγ hγ' href x
  have he : 0 < e := R.envelopeDensity_pos href x
  have hlog : loss R γ hγ.le hγ' A x - loss R γ hγ.le hγ' B x =
      Real.log (b / a) := by
    change -Real.log (a / e) - -Real.log (b / e) = _
    rw [Real.log_div ha.ne' he.ne', Real.log_div hb.ne' he.ne', Real.log_div hb.ne' ha.ne']
    ring
  rw [hlog]
  apply (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans_eq
  rw [sampleGradient, real_inner_smul_left, real_inner_comm,
    ← ModelLipschitz.fittedDensity_difference]
  change b / a - 1 = -a⁻¹ * (a - b)
  field_simp
  ring

/-- The actual single-sample gradient obeys the same uniform G as the loss. -/
theorem sampleGradient_norm_le (R : OrthonormalReferences μ J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (A : Feasible J N) (x : X) :
    ‖sampleGradient R γ hγ.le hγ' A x‖ ≤
      ModelLipschitz.lipschitzConstant (J := J) (N := N) γ := by
  let a := R.fittedDensity A γ hγ.le hγ' x
  let e := R.envelopeDensity x
  let M := ModelLipschitz.size (J := J) (N := N)
  have ha : 0 < a := R.fittedDensity_pos A γ hγ hγ' href x
  have he : 0 < e := R.envelopeDensity_pos href x
  have hM : 0 < M := ModelLipschitz.size_pos
  have hfloor : γ * e ≤ a := smooth_ge_floor
    (b := fun x => R.envelopeDensity x) hγ.le hγ' (R.rawDensity A).nonneg
    (R.referenceDensity A).nonneg x
  have hc := LossGeometry.coefficients_norm_le γ hγ.le hγ'
    (fun j => R.reference j x) (fun j => R.feature j x)
    (fun j => (R.reference j).nonneg x) (fun j => R.one_le_feature_sq_sum j x)
  rw [LossGeometry.envelopeSum, ← R.envelope_scaled x] at hc
  change _ ≤ Real.sqrt M * (M * e) at hc
  rw [sampleGradient, norm_smul]
  change ‖-a⁻¹‖ * _ ≤ _
  rw [Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr ha)]
  calc
    a⁻¹ * _ ≤ a⁻¹ * (Real.sqrt M * (M * e)) :=
      mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr ha.le)
    _ ≤ (γ * e)⁻¹ * (Real.sqrt M * (M * e)) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hγ he) hfloor) (by positivity)
    _ = _ := by
      change (γ * e)⁻¹ * (Real.sqrt M * (M * e)) = M * Real.sqrt M / γ
      field_simp

def empiricalRisk {n : ℕ} (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (sample : Fin n → X) (A : Feasible J N) : ℝ :=
  (∑ i, loss R γ hγ hγ' A (sample i)) / n

def empiricalGradient {n : ℕ} (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (sample : Fin n → X) (A : Feasible J N) :
    EuclideanSpace ℝ (J × N × N) :=
  (n : ℝ)⁻¹ • ∑ i, sampleGradient R γ hγ hγ' A (sample i)

/-- The explicitly computed empirical gradient is a subgradient of the
actual empirical relative-log-risk on all feasible PSD matrices. -/
theorem empirical_support {n : ℕ} (hn : 0 < n) (R : OrthonormalReferences μ J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (sample : Fin n → X) (A B : Feasible J N) :
    empiricalRisk R γ hγ.le hγ' sample A - empiricalRisk R γ hγ.le hγ' sample B ≤
      inner ℝ (empiricalGradient R γ hγ.le hγ' sample A)
        (ParameterGeometry.parameter A - ParameterGeometry.parameter B) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empiricalRisk, empiricalRisk, ← sub_div, ← Finset.sum_sub_distrib,
    empiricalGradient, real_inner_smul_left, sum_inner]
  rw [div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn0.le)
  exact Finset.sum_le_sum fun i _ => sample_support R γ hγ hγ' href A B (sample i)

theorem empiricalGradient_norm_le {n : ℕ} (hn : 0 < n) (R : OrthonormalReferences μ J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (sample : Fin n → X) (A : Feasible J N) :
    ‖empiricalGradient R γ hγ.le hγ' sample A‖ ≤
      ModelLipschitz.lipschitzConstant (J := J) (N := N) γ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empiricalGradient, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn0)]
  calc
    (n : ℝ)⁻¹ * ‖∑ i, sampleGradient R γ hγ.le hγ' A (sample i)‖ ≤
        (n : ℝ)⁻¹ * ∑ i, ‖sampleGradient R γ hγ.le hγ' A (sample i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn0.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n,
        ModelLipschitz.lipschitzConstant (J := J) (N := N) γ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn0.le)
      exact Finset.sum_le_sum fun i _ => sampleGradient_norm_le R γ hγ hγ' href A (sample i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]

end GMM.EmpiricalGradient

end

/-! ## Optimization -/
/-!
# Projected subgradient optimization

An exact nearest-point projection on a nonempty complete convex subset of a
real inner-product space is constructed from mathlib's Hilbert projection
theorem. The iterates, feasibility, distance telescoping, and averaged objective
bound are proved below. The function's subgradient inequality and a bound on
subgradient norms are explicit inputs; an optimization accuracy claim is not
an input. The projection is a mathematical construction, not an executable
finite-precision PSD projection algorithm.
-/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace GMM.Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A domain on which the Hilbert nearest-point theorem applies. -/
structure Domain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  carrier : Set E
  nonempty : carrier.Nonempty
  complete : IsComplete carrier
  convex : Convex ℝ carrier

namespace Domain

/-- Closed convex subsets of a complete space give projection domains. -/
def ofClosed [CompleteSpace E] (K : Set E) (hK : K.Nonempty)
    (hclosed : IsClosed K) (hconvex : Convex ℝ K) : Domain E where
  carrier := K
  nonempty := hK
  complete := hclosed.isComplete
  convex := hconvex

variable (D : Domain E)

/-- Exact nearest-point projection, constructed using completeness and convexity. -/
def project (z : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex D.nonempty D.complete D.convex z)

theorem project_spec (z : E) :
    D.project z ∈ D.carrier ∧ ‖z - D.project z‖ = ⨅ w : D.carrier, ‖z - w‖ :=
  Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex D.nonempty D.complete D.convex z)

@[simp] theorem project_mem (z : E) : D.project z ∈ D.carrier := (D.project_spec z).1

/-- Projection cannot increase distance to a comparator in the domain. -/
theorem project_sq_le (z u : E) (hu : u ∈ D.carrier) :
    ‖D.project z - u‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by
  have hi := (norm_eq_iInf_iff_real_inner_le_zero D.convex (D.project_mem z)).mp
    (D.project_spec z).2 u hu
  have he : ‖z - u‖ ^ 2 = ‖z - D.project z‖ ^ 2 -
      2 * ⟪z - D.project z, u - D.project z⟫_ℝ + ‖u - D.project z‖ ^ 2 := by
    rw [← norm_sub_sq_real]
    congr 2
    abel
  rw [norm_sub_rev u (D.project z)] at he
  nlinarith [sq_nonneg ‖z - D.project z‖]

/-- The actual projected subgradient iteration, with a constant step size. -/
def iterate (D : Domain E) (g : E → E) (η : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => D.project (iterate D g η x₀ t - η • g (iterate D g η x₀ t))

@[simp] theorem iterate_zero (g : E → E) (η : ℝ) (x₀ : E) :
    D.iterate g η x₀ 0 = x₀ := rfl

@[simp] theorem iterate_succ (g : E → E) (η : ℝ) (x₀ : E) (t : ℕ) :
    D.iterate g η x₀ (t + 1) =
      D.project (D.iterate g η x₀ t - η • g (D.iterate g η x₀ t)) := rfl

theorem iterate_mem (g : E → E) (η : ℝ) (x₀ : E) (hx₀ : x₀ ∈ D.carrier)
    (t : ℕ) : D.iterate g η x₀ t ∈ D.carrier := by
  cases t with
  | zero => exact hx₀
  | succ t => exact D.project_mem _

/-- The average of the first `T` iterates. Bounds below require `T > 0`. -/
def average (g : E → E) (η : ℝ) (x₀ : E) (T : ℕ) : E :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, D.iterate g η x₀ t

theorem average_eq_centerMass (g : E → E) (η : ℝ) (x₀ : E) (T : ℕ) :
    D.average g η x₀ T =
      (Finset.range T).centerMass (fun _ => (1 : ℝ)) (D.iterate g η x₀) := by
  simp [average, Finset.centerMass]

theorem average_mem (g : E → E) (η : ℝ) (x₀ : E) (hx₀ : x₀ ∈ D.carrier)
    (T : ℕ) (hT : 0 < T) : D.average g η x₀ T ∈ D.carrier := by
  rw [D.average_eq_centerMass]
  exact D.convex.centerMass_mem (by intro; simp) (by simpa using hT)
    (fun t _ => D.iterate_mem g η x₀ hx₀ t)

end Domain

/-- A chosen subgradient field, in the inner-product convention used by the
projected update. This is the ordinary first-order subgradient inequality. -/
def IsSubgradientOn (f : E → ℝ) (K : Set E) (g : E → E) : Prop :=
  ∀ x ∈ K, ∀ u ∈ K, f x - f u ≤ ⟪g x, x - u⟫_ℝ

/-- A globally defined supporting subgradient on a convex domain already
implies convexity of the objective on that domain. -/
theorem IsSubgradientOn.convexOn {f : E → ℝ} {K : Set E} {g : E → E}
    (hgrad : IsSubgradientOn f K g) (hK : Convex ℝ K) : ConvexOn ℝ K f := by
  refine ⟨hK, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ K := hK hx hy ha hb hab
  have hax := mul_le_mul_of_nonneg_left (hgrad z hz x hx) ha
  have hby := mul_le_mul_of_nonneg_left (hgrad z hz y hy) hb
  have hzero : a • (z - x) + b • (z - y) = 0 := by
    calc
      _ = (a + b) • z - (a • x + b • y) := by
        simp only [smul_sub, add_smul]
        abel
      _ = 0 := by rw [hab, one_smul]; exact sub_self _
  have hi : a * ⟪g z, z - x⟫_ℝ + b * ⟪g z, z - y⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right,
      ← inner_add_right, hzero, inner_zero_right]
  have hsum : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  change f z ≤ a * f x + b * f y
  nlinarith

/-- One projected step decreases squared comparator distance, up to the
standard first-order and quadratic step-size terms. -/
theorem projected_step_sq_le (D : Domain E) (x u v : E) (hu : u ∈ D.carrier)
    (η : ℝ) (hη : 0 ≤ η) :
    ‖D.project (x - η • v) - u‖ ^ 2 ≤
      ‖x - u‖ ^ 2 - 2 * η * ⟪v, x - u⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖(x - η • v) - u‖ ^ 2 := D.project_sq_le _ u hu
    _ = _ := by
      have he : x - η • v - u = x - u - η • v := by abel
      rw [he, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - u) v,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      ring

/-- The deterministic one-step loss inequality used in the regret proof. -/
theorem step_loss_bound (D : Domain E) (f : E → ℝ) (g : E → E)
    (hgrad : IsSubgradientOn f D.carrier g) (G : ℝ)
    (hG : ∀ x ∈ D.carrier, ‖g x‖ ≤ G)
    (η : ℝ) (hη : 0 ≤ η) (x u : E) (hx : x ∈ D.carrier) (hu : u ∈ D.carrier) :
    2 * η * (f x - f u) ≤
      ‖x - u‖ ^ 2 - ‖D.project (x - η • g x) - u‖ ^ 2 + η ^ 2 * G ^ 2 := by
  have hs := projected_step_sq_le D x u (g x) hu η hη
  have hg := hgrad x hx u hu
  have hb := hG x hx
  have hsq : ‖g x‖ ^ 2 ≤ G ^ 2 := sq_le_sq₀ (norm_nonneg _) (le_trans (norm_nonneg _) hb) |>.mpr hb
  have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg η)
  have hi := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * η)
  linarith

/-- Squared-distance telescoping for the actual projected iterates.

This finite-time regret bound follows by induction; no approximate-minimizer
or `hopt` hypothesis occurs. -/
theorem regret_bound (D : Domain E) (f : E → ℝ) (g : E → E)
    (hgrad : IsSubgradientOn f D.carrier g) (G : ℝ)
    (hG : ∀ x ∈ D.carrier, ‖g x‖ ≤ G)
    (η : ℝ) (hη : 0 ≤ η) (x₀ u : E) (hx₀ : x₀ ∈ D.carrier) (hu : u ∈ D.carrier)
    (T : ℕ) :
    2 * η * (∑ t ∈ Finset.range T, (f (D.iterate g η x₀ t) - f u)) ≤
      ‖x₀ - u‖ ^ 2 - ‖D.iterate g η x₀ T - u‖ ^ 2 + (T : ℝ) * η ^ 2 * G ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hs := step_loss_bound D f g hgrad G hG η hη
      (D.iterate g η x₀ T) u (D.iterate_mem g η x₀ hx₀ T) hu
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Domain.iterate_succ]
    linarith

/-- Convexity converts average iterate losses into the loss at the average. -/
theorem average_loss_le (D : Domain E) (f : E → ℝ) (hf : ConvexOn ℝ D.carrier f)
    (g : E → E) (η : ℝ) (x₀ : E) (hx₀ : x₀ ∈ D.carrier)
    (T : ℕ) (hT : 0 < T) :
    f (D.average g η x₀ T) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (D.iterate g η x₀ t) := by
  rw [D.average_eq_centerMass]
  have h := hf.map_centerMass_le (t := Finset.range T) (w := fun _ => (1 : ℝ))
    (p := D.iterate g η x₀) (by intro; simp) (by simpa using hT)
    (fun t _ => D.iterate_mem g η x₀ hx₀ t)
  simpa [Finset.centerMass, Function.comp_def] using h

/-- The finite-time optimization guarantee for the averaged projected iterate. -/
theorem average_gap_bound (D : Domain E) (f : E → ℝ) (hf : ConvexOn ℝ D.carrier f)
    (g : E → E) (hgrad : IsSubgradientOn f D.carrier g) (G : ℝ)
    (hG : ∀ x ∈ D.carrier, ‖g x‖ ≤ G)
    (η : ℝ) (hη : 0 < η) (x₀ u : E) (hx₀ : x₀ ∈ D.carrier) (hu : u ∈ D.carrier)
    (T : ℕ) (hT : 0 < T) :
    f (D.average g η x₀ T) - f u ≤
      ‖x₀ - u‖ ^ 2 / (2 * η * (T : ℝ)) + η * G ^ 2 / 2 := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hs := regret_bound D f g hgrad G hG η hη.le x₀ u hx₀ hu T
  have ha := average_loss_le D f hf g η x₀ hx₀ T hT
  have ha' := mul_le_mul_of_nonneg_left ha hTr.le
  rw [← mul_assoc, mul_inv_cancel₀ hTr.ne', one_mul] at ha'
  have had : (T : ℝ) * (f (D.average g η x₀ T) - f u) ≤
      ∑ t ∈ Finset.range T, (f (D.iterate g η x₀ t) - f u) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have ham := mul_le_mul_of_nonneg_left had (by positivity : 0 ≤ 2 * η)
  calc
    _ ≤ (‖x₀ - u‖ ^ 2 + (T : ℝ) * η ^ 2 * G ^ 2) / (2 * η * (T : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg ‖D.iterate g η x₀ T - u‖]
    _ = _ := by field_simp

/-- For a domain contained in the unit ball, step size `2 / (G √T)` gives
optimization error at most `2G / √T`. This is an actual theorem about the
constructed projected iterates, rather than an assumed optimizer tolerance. -/
theorem unit_ball_rate (D : Domain E) (f : E → ℝ) (hf : ConvexOn ℝ D.carrier f)
    (g : E → E) (hgrad : IsSubgradientOn f D.carrier g) (G : ℝ) (hGpos : 0 < G)
    (hG : ∀ x ∈ D.carrier, ‖g x‖ ≤ G)
    (hradius : ∀ x ∈ D.carrier, ‖x‖ ≤ 1)
    (x₀ u : E) (hx₀ : x₀ ∈ D.carrier) (hu : u ∈ D.carrier)
    (T : ℕ) (hT : 0 < T) :
    f (D.average g (2 / (G * Real.sqrt T)) x₀ T) ≤ f u + 2 * G / Real.sqrt T := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTr
  have hη : (0 : ℝ) < 2 / (G * Real.sqrt T) := by positivity
  have hd : ‖x₀ - u‖ ≤ 2 :=
    (norm_sub_le x₀ u).trans (by linarith [hradius x₀ hx₀, hradius u hu])
  have hd2 : ‖x₀ - u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x₀ - u)]
  have hb := average_gap_bound D f hf g hgrad G hG
    (2 / (G * Real.sqrt T)) hη x₀ u hx₀ hu T hT
  have hb' : ‖x₀ - u‖ ^ 2 / (2 * (2 / (G * Real.sqrt T)) * (T : ℝ)) ≤
      4 / (2 * (2 / (G * Real.sqrt T)) * (T : ℝ)) :=
    div_le_div_of_nonneg_right hd2 (by positivity)
  have he : 4 / (2 * (2 / (G * Real.sqrt T)) * (T : ℝ)) +
      (2 / (G * Real.sqrt T)) * G ^ 2 / 2 = 2 * G / Real.sqrt T := by
    have hs := Real.sq_sqrt hTr.le
    field_simp
    nlinarith
  linarith

/-- A concrete iteration budget for any requested positive optimization
accuracy: `4 G² ≤ τ² T` implies objective gap at most `τ`. -/
theorem unit_ball_accuracy (D : Domain E) (f : E → ℝ) (hf : ConvexOn ℝ D.carrier f)
    (g : E → E) (hgrad : IsSubgradientOn f D.carrier g) (G : ℝ) (hGpos : 0 < G)
    (hG : ∀ x ∈ D.carrier, ‖g x‖ ≤ G)
    (hradius : ∀ x ∈ D.carrier, ‖x‖ ≤ 1)
    (x₀ u : E) (hx₀ : x₀ ∈ D.carrier) (hu : u ∈ D.carrier)
    (T : ℕ) (hT : 0 < T) (τ : ℝ) (hτ : 0 < τ)
    (hbudget : 4 * G ^ 2 ≤ τ ^ 2 * (T : ℝ)) :
    f (D.average g (2 / (G * Real.sqrt T)) x₀ T) ≤ f u + τ := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTr
  have hsq : (2 * G) ^ 2 ≤ (τ * Real.sqrt (T : ℝ)) ^ 2 := by
    rw [mul_pow τ, Real.sq_sqrt hTr.le]
    nlinarith
  have hprod : 2 * G ≤ τ * Real.sqrt (T : ℝ) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hrate : 2 * G / Real.sqrt (T : ℝ) ≤ τ := (div_le_iff₀ hsqrt).mpr hprod
  exact (unit_ball_rate D f hf g hgrad G hGpos hG hradius x₀ u hx₀ hu T hT).trans
    (add_le_add le_rfl hrate)

end GMM.Optimization

end

/-! ## ParameterDomain -/
/-!
# The actual closed convex domain for projected PSD optimization

The carrier is exactly the flat Euclidean image of feasible PSD block
families. Its defining PSD and unit-trace constraints are proved closed and
convex, so Hilbert nearest-point projection applies to this concrete set.
-/

noncomputable section

open scoped BigOperators

namespace GMM.ParameterDomain

variable {J N : Type*} [Fintype J] [Fintype N]

/-- Recover the `j`th matrix from the flat coordinates. -/
def block (z : EuclideanSpace ℝ (J × N × N)) (j : J) : Matrix N N ℝ :=
  fun a b => z (j, a, b)

/-- Exactly the Euclidean image of feasible PSD parameters. -/
def carrier : Set (EuclideanSpace ℝ (J × N × N)) := Set.range ParameterGeometry.parameter

theorem mem_carrier_iff (z : EuclideanSpace ℝ (J × N × N)) :
    z ∈ carrier ↔ (∀ j, (block z j).PosSemidef) ∧ ∑ j, (block z j).trace = 1 := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.psd, A.total_trace⟩
  · rintro ⟨hpsd, htrace⟩
    refine ⟨⟨block z, hpsd, htrace⟩, ?_⟩
    ext t
    rcases t with ⟨j, a, b⟩
    rfl

/-- Recover a certified feasible family from a point of the parameter domain. -/
def ofMem (z : EuclideanSpace ℝ (J × N × N)) (hz : z ∈ carrier) : Feasible J N :=
  ⟨block z, (mem_carrier_iff z).mp hz |>.1, (mem_carrier_iff z).mp hz |>.2⟩

@[simp]
theorem parameter_ofMem (z : EuclideanSpace ℝ (J × N × N)) (hz : z ∈ carrier) :
    ParameterGeometry.parameter (ofMem z hz) = z := by
  ext t
  rcases t with ⟨j, a, b⟩
  rfl

theorem parameter_mem (A : Feasible J N) : ParameterGeometry.parameter A ∈ carrier := ⟨A, rfl⟩

theorem ofMem_parameter (A : Feasible J N) :
    ofMem (ParameterGeometry.parameter A) (parameter_mem A) = A := by
  apply ParameterGeometry.parameter_injective
  exact parameter_ofMem _ _

omit [Fintype J] [Fintype N] in
theorem block_continuous (j : J) :
    Continuous (fun z : EuclideanSpace ℝ (J × N × N) => block z j) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  exact PiLp.continuous_apply 2 _ (j, a, b)

theorem totalTrace_continuous :
    Continuous (fun z : EuclideanSpace ℝ (J × N × N) => ∑ j, (block z j).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, block]
  fun_prop

/-- PSD blocks and a unit total trace define a closed Euclidean set. -/
theorem carrier_isClosed : IsClosed (carrier (J := J) (N := N)) := by
  have heq : carrier (J := J) (N := N) =
      (⋂ j, {z | (block z j).PosSemidef}) ∩ {z | ∑ j, (block z j).trace = 1} := by
    ext z
    simp only [mem_carrier_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact (isClosed_iInter fun j => Matrix.posSemidef_is_closed.preimage (block_continuous j)).inter
    (isClosed_eq totalTrace_continuous continuous_const)

omit [Fintype J] [Fintype N] in
theorem block_combo (z w : EuclideanSpace ℝ (J × N × N)) (a b : ℝ) (j : J) :
    block (a • z + b • w) j = a • block z j + b • block w j := by
  ext i k
  rfl

/-- Nonnegative convex combinations preserve every PSD block and the unit trace. -/
theorem carrier_convex : Convex ℝ (carrier (J := J) (N := N)) := by
  intro z hz w hw a b ha hb hab
  have hz' := (mem_carrier_iff z).mp hz
  have hw' := (mem_carrier_iff w).mp hw
  apply (mem_carrier_iff _).mpr
  constructor
  · intro j
    rw [block_combo]
    exact ((hz'.1 j).smul ha).add ((hw'.1 j).smul hb)
  · simp only [block_combo, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hz'.2, hw'.2, mul_one, hab]

theorem carrier_complete : IsComplete (carrier (J := J) (N := N)) :=
  carrier_isClosed.isComplete

theorem carrier_norm_le_one {z : EuclideanSpace ℝ (J × N × N)} (hz : z ∈ carrier) :
    ‖z‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := hz
  exact ParameterGeometry.parameter_norm_le_one A

theorem carrier_nonempty [Nonempty J] [Nonempty N] :
    (carrier (J := J) (N := N)).Nonempty :=
  ⟨ParameterGeometry.parameter ParameterGeometry.uniformFeasible, parameter_mem _⟩

/-- The certified concrete domain consumed by projected subgradient descent. -/
def domain [Nonempty J] [Nonempty N] :
    Optimization.Domain (EuclideanSpace ℝ (J × N × N)) :=
  Optimization.Domain.ofClosed carrier carrier_nonempty carrier_isClosed carrier_convex

@[simp]
theorem domain_carrier [Nonempty J] [Nonempty N] :
    (domain (J := J) (N := N)).carrier = carrier := rfl

end GMM.ParameterDomain

end

/-! ## ModelOptimization -/
/-!
# Actual projected optimization of the finite PSD density model

The empirical objective and its explicit gradient are extended to the ambient
Euclidean parameter space using the inverse of the injective parameter map.
The proved closed convex PSD domain is used for exact Hilbert projection.
Averaging the actual iterates, then decoding, yields a certified feasible
family whose empirical error obeys the explicit iteration budget below.

This is an exact-real mathematical learner. The nearest-point projection is
noncomputable; numerical implementation and bit complexity are separate.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators

namespace GMM.ModelOptimization

variable {X J N : Type*} [MeasurableSpace X] [Fintype J] [Fintype N]
  [DecidableEq N] [Nonempty J] [Nonempty N] {μ : Measure X}

/-- An ambient decoder, equal to the genuine inverse on the feasible image. -/
def decode (z : EuclideanSpace ℝ (J × N × N)) : Feasible J N :=
  Function.invFun ParameterGeometry.parameter z

omit [DecidableEq N] in
@[simp]
theorem decode_parameter (A : Feasible J N) : decode (ParameterGeometry.parameter A) = A :=
  Function.leftInverse_invFun ParameterGeometry.parameter_injective A

omit [DecidableEq N] in
theorem parameter_decode (z : EuclideanSpace ℝ (J × N × N))
    (hz : z ∈ ParameterDomain.carrier) : ParameterGeometry.parameter (decode z) = z :=
  Function.invFun_eq hz

/-- Ambient objective whose restriction is the actual empirical relative log-risk. -/
def ambientRisk {n : ℕ} (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (sample : Fin n → X)
    (z : EuclideanSpace ℝ (J × N × N)) : ℝ :=
  EmpiricalGradient.empiricalRisk R γ hγ hγ' sample (decode z)

/-- Ambient chosen subgradient field, equal to the actual empirical gradient
at every feasible parameter vector. -/
def ambientGradient {n : ℕ} (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (sample : Fin n → X)
    (z : EuclideanSpace ℝ (J × N × N)) : EuclideanSpace ℝ (J × N × N) :=
  EmpiricalGradient.empiricalGradient R γ hγ hγ' sample (decode z)

@[simp]
theorem ambientRisk_parameter {n : ℕ} (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (sample : Fin n → X) (A : Feasible J N) :
    ambientRisk R γ hγ hγ' sample (ParameterGeometry.parameter A) =
      EmpiricalGradient.empiricalRisk R γ hγ hγ' sample A := by
  simp only [ambientRisk, decode_parameter]

/-- The explicit gradient supplies the required supporting planes on the
actual closed convex PSD parameter domain. -/
theorem ambient_subgradient {n : ℕ} (hn : 0 < n) (R : OrthonormalReferences μ J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (sample : Fin n → X) :
    Optimization.IsSubgradientOn (ambientRisk R γ hγ.le hγ' sample)
      (ParameterDomain.domain (J := J) (N := N)).carrier
      (ambientGradient R γ hγ.le hγ' sample) := by
  intro z hz w hw
  have h := EmpiricalGradient.empirical_support hn R γ hγ hγ' href sample (decode z) (decode w)
  simpa only [ambientRisk, ambientGradient, parameter_decode z hz, parameter_decode w hw] using h

theorem ambient_convex {n : ℕ} (hn : 0 < n) (R : OrthonormalReferences μ J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (sample : Fin n → X) :
    ConvexOn ℝ (ParameterDomain.domain (J := J) (N := N)).carrier
      (ambientRisk R γ hγ.le hγ' sample) :=
  (ambient_subgradient hn R γ hγ hγ' href sample).convexOn ParameterDomain.domain.convex

theorem ambientGradient_norm_le {n : ℕ} (hn : 0 < n) (R : OrthonormalReferences μ J N)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (sample : Fin n → X)
    (z : EuclideanSpace ℝ (J × N × N)) :
    ‖ambientGradient R γ hγ.le hγ' sample z‖ ≤
      ModelLipschitz.lipschitzConstant (J := J) (N := N) γ :=
  EmpiricalGradient.empiricalGradient_norm_le hn R γ hγ hγ' href sample (decode z)

/-- The fixed feasible initialization. -/
def initial : EuclideanSpace ℝ (J × N × N) :=
  ParameterGeometry.parameter ParameterGeometry.uniformFeasible

/-- The step size used by the projected empirical optimization theorem. -/
def stepSize (γ : ℝ) (T : ℕ) : ℝ :=
  2 / (ModelLipschitz.lipschitzConstant (J := J) (N := N) γ * Real.sqrt T)

/-- The actual averaged projected subgradient learner, decoded to PSD blocks. -/
def fit {n : ℕ} (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (sample : Fin n → X) (T : ℕ) : Feasible J N :=
  decode (ParameterDomain.domain.average (ambientGradient R γ hγ hγ' sample)
    (stepSize (J := J) (N := N) γ T) initial T)

/-- Decoding the averaged point loses no information: its parameter vector is
exactly the average of the actual projected iterates. -/
theorem parameter_fit {n : ℕ} (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (sample : Fin n → X) (T : ℕ) (hT : 0 < T) :
    ParameterGeometry.parameter (fit R γ hγ hγ' sample T) =
      ParameterDomain.domain.average (ambientGradient R γ hγ hγ' sample)
        (stepSize (J := J) (N := N) γ T) initial T := by
  apply parameter_decode
  exact ParameterDomain.domain.average_mem _ _ _ (ParameterDomain.parameter_mem _) T hT

/-- Finite-time empirical optimization against every feasible PSD comparator.
All objective, gradient, domain, projection, and iteration ingredients are
proved for the concrete model. -/
theorem empirical_optimization_rate {n : ℕ} (hn : 0 < n)
    (R : OrthonormalReferences μ J N) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (sample : Fin n → X)
    (T : ℕ) (hT : 0 < T) (A : Feasible J N) :
    EmpiricalGradient.empiricalRisk R γ hγ.le hγ' sample (fit R γ hγ.le hγ' sample T) ≤
      EmpiricalGradient.empiricalRisk R γ hγ.le hγ' sample A +
        2 * ModelLipschitz.lipschitzConstant (J := J) (N := N) γ / Real.sqrt T := by
  have h := Optimization.unit_ball_rate ParameterDomain.domain
    (ambientRisk R γ hγ.le hγ' sample) (ambient_convex hn R γ hγ hγ' href sample)
    (ambientGradient R γ hγ.le hγ' sample) (ambient_subgradient hn R γ hγ hγ' href sample)
    (ModelLipschitz.lipschitzConstant (J := J) (N := N) γ)
    (ModelLipschitz.lipschitzConstant_pos hγ)
    (fun z _ => ambientGradient_norm_le hn R γ hγ hγ' href sample z)
    (fun _ hz => ParameterDomain.carrier_norm_le_one hz)
    initial (ParameterGeometry.parameter A) (ParameterDomain.parameter_mem _)
    (ParameterDomain.parameter_mem A) T hT
  simpa only [ambientRisk, decode_parameter, fit, stepSize] using h

/-- A concrete iteration budget proves the empirical tolerance `τ`, so the
statistical oracle theorem does not need an assumed approximate optimizer. -/
theorem empirical_optimization_accuracy {n : ℕ} (hn : 0 < n)
    (R : OrthonormalReferences μ J N) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (sample : Fin n → X)
    (T : ℕ) (hT : 0 < T) (τ : ℝ) (hτ : 0 < τ)
    (hbudget : 4 * ModelLipschitz.lipschitzConstant (J := J) (N := N) γ ^ 2 ≤
      τ ^ 2 * (T : ℝ)) (A : Feasible J N) :
    EmpiricalGradient.empiricalRisk R γ hγ.le hγ' sample (fit R γ hγ.le hγ' sample T) ≤
      EmpiricalGradient.empiricalRisk R γ hγ.le hγ' sample A + τ := by
  have h := Optimization.unit_ball_accuracy ParameterDomain.domain
    (ambientRisk R γ hγ.le hγ' sample) (ambient_convex hn R γ hγ hγ' href sample)
    (ambientGradient R γ hγ.le hγ' sample) (ambient_subgradient hn R γ hγ hγ' href sample)
    (ModelLipschitz.lipschitzConstant (J := J) (N := N) γ)
    (ModelLipschitz.lipschitzConstant_pos hγ)
    (fun z _ => ambientGradient_norm_le hn R γ hγ hγ' href sample z)
    (fun _ hz => ParameterDomain.carrier_norm_le_one hz)
    initial (ParameterGeometry.parameter A) (ParameterDomain.parameter_mem _)
    (ParameterDomain.parameter_mem A) T hT τ hτ hbudget
  simpa only [ambientRisk, decode_parameter, fit, stepSize] using h

end GMM.ModelOptimization

end

/-! ## ModelConcentration -/
/-!
# Uniform concentration for the actual PSD relative-log-loss model

This file combines the certified model, its pointwise Lipschitz constant,
the internal finite PSD net, and independent-sample Hoeffding concentration.
The sample law is the probability measure associated with the target density.
The conclusion is the paper's uniform-deviation probability bound with
`B = log((J*N)/γ)` and `G = (J*N) * sqrt(J*N) / γ`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace GMM.ModelConcentration

variable {X J N : Type*} [MeasurableSpace X] [Fintype J] [Fintype N]
  [DecidableEq N] [Nonempty J] [Nonempty N] {μ : Measure X}

/-- The fitted model's relative logarithmic loss against the common envelope. -/
def modelLoss (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (A : Feasible J N) : X → ℝ :=
  relativeLoss (R.fittedDensity A γ hγ hγ') R.envelopeDensity

/-- The exact length of the loss interval. -/
def lossWidth (γ : ℝ) : ℝ := Real.log (ModelLipschitz.size (J := J) (N := N) / γ)

omit [DecidableEq N] in
theorem lossInterval_width {γ : ℝ} (hγ : 0 < γ) :
    Real.log (1 / γ) - -Real.log (ModelLipschitz.size (J := J) (N := N)) =
      lossWidth (J := J) (N := N) γ := by
  unfold lossWidth
  rw [Real.log_div ModelLipschitz.size_pos.ne' hγ.ne']
  simp only [one_div, Real.log_inv]
  ring

omit [DecidableEq N] in
theorem lossWidth_pos {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) :
    0 < lossWidth (J := J) (N := N) γ := by
  have hJ : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card J)
  have hN : (1 : ℝ) ≤ Fintype.card N := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card N)
  have hM : 1 ≤ ModelLipschitz.size (J := J) (N := N) := by
    dsimp [ModelLipschitz.size]
    nlinarith
  apply Real.log_pos
  apply (lt_div_iff₀ hγ).mpr
  nlinarith

theorem modelLoss_aemeasurable (R : OrthonormalReferences μ J N) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (A : Feasible J N) :
    AEMeasurable (modelLoss R γ hγ hγ' A) μ :=
  ((R.fittedDensity A γ hγ hγ').integrable.aestronglyMeasurable.aemeasurable.div
    R.envelopeDensity.integrable.aestronglyMeasurable.aemeasurable).log.neg

theorem modelLoss_aemeasurable_toMeasure (R : OrthonormalReferences μ J N)
    (q : Density μ) (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (A : Feasible J N) :
    AEMeasurable (modelLoss R γ hγ hγ' A) q.toMeasure :=
  (modelLoss_aemeasurable R γ hγ hγ' A).mono_ac q.toMeasure_absolutelyContinuous

/-- Boundedness supplies integrability of every population relative loss. -/
theorem modelLoss_integrable (R : OrthonormalReferences μ J N)
    (q : Density μ) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (A : Feasible J N) :
    Integrable (modelLoss R γ hγ.le hγ' A) q.toMeasure := by
  apply Integrable.of_mem_Icc (-Real.log (ModelLipschitz.size (J := J) (N := N)))
    (Real.log (1 / γ)) (modelLoss_aemeasurable_toMeasure R q γ hγ.le hγ' A)
  exact ae_of_all _ fun x => R.fitted_relativeLoss_bounds A γ hγ hγ' href x

theorem weighted_modelLoss_integrable (R : OrthonormalReferences μ J N)
    (q : Density μ) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (A : Feasible J N) :
    Integrable (fun x => q x * modelLoss R γ hγ.le hγ' A x) μ :=
  (q.integrable_toMeasure_iff _).mp (modelLoss_integrable R q γ hγ hγ' href A)

/-- Full uniform-deviation probability bound for the actual fitted PSD losses.

The independence and common-law assumptions describe the data distribution.
The net, its size, loss boundedness, loss integrability, and pointwise Lipschitz
constant are conclusions of earlier proofs, not assumptions of this theorem.
The left-hand side is outer probability; thus the result does not conceal a
measurability assumption on the supremum over every feasible matrix family.
-/
theorem uniform_model_deviation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : OrthonormalReferences μ J N) (q : Density μ)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x)
    {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → X)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) = q.toMeasure)
    {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ)
    (hsample : (2 * lossWidth (J := J) (N := N) γ ^ 2 / ζ ^ 2) *
      ((Fintype.card J : ℝ) * (Fintype.card N : ℝ) ^ 2 *
        Real.log (1 + 8 * ModelLipschitz.lipschitzConstant (J := J) (N := N) γ / ζ) +
          Real.log (2 / δ)) ≤ n) :
    P.real {ω | ∃ A : Feasible J N,
      ζ < |Concentration.empiricalMean
        (fun i u => modelLoss R γ hγ.le hγ' A (sample i u)) ω -
          ∫ x, q x * modelLoss R γ hγ.le hγ' A x ∂μ|} ≤ δ := by
  have hab : -Real.log (ModelLipschitz.size (J := J) (N := N)) < Real.log (1 / γ) := by
    have h := lossWidth_pos (J := J) (N := N) hγ hγ'
    rw [← lossInterval_width hγ] at h
    linarith
  have hs : (2 * (Real.log (1 / γ) - -Real.log (ModelLipschitz.size (J := J) (N := N))) ^ 2 /
      ζ ^ 2) * ((Fintype.card J : ℝ) * (Fintype.card N : ℝ) ^ 2 *
        Real.log (1 + 8 * ModelLipschitz.lipschitzConstant (J := J) (N := N) γ / ζ) +
          Real.log (2 / δ)) ≤ n := by
    simpa only [lossInterval_width hγ] using hsample
  have h := ParameterGeometry.feasible_uniform_hoeffding_iid hn sample hindep hmeas hlaw
    (modelLoss R γ hγ.le hγ') (modelLoss_aemeasurable_toMeasure R q γ hγ.le hγ') hab
    (fun A => ae_of_all _ fun x => R.fitted_relativeLoss_bounds A γ hγ hγ' href x)
    (ModelLipschitz.lipschitzConstant_pos hγ) hζ hδ
    (ModelLipschitz.modelLoss_lipschitz R γ hγ hγ' href) hs
  simpa only [q.integral_toMeasure] using h

end GMM.ModelConcentration

end

/-! ## Learner -/
/-!
# A certified finite-iteration density learner and its failure probability

The estimator is the actual averaged projected subgradient iterate, started
from uniform identity blocks. Its output is a normalized fitted density.
The sample and iteration budgets imply the statistical and optimization
events used by the deterministic learning reduction.

The component theorem explicitly retains the reference-list, weighted
square-root approximation, and positive-log moment certificates. It does not
assume a uniform deviation event or an optimizer's achieved tolerance.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GMM.Learner

variable {X J N : Type*} [MeasurableSpace X] [Fintype J] [Fintype N]
  [DecidableEq N] [Nonempty J] [Nonempty N] {μ : Measure X}

/-- Equal statistical and optimization allocations from the manuscript. -/
def tolerance (ε : ℝ) : ℝ := ε ^ 2 / 16

theorem tolerance_pos {ε : ℝ} (hε : 0 < ε) : 0 < tolerance ε := by
  unfold tolerance
  positivity

/-- The explicit sufficient sample size, before rounding up to a natural number. -/
def sampleRequirement (ε δ : ℝ) : ℝ :=
  (2 * ModelConcentration.lossWidth (J := J) (N := N) (Budget.gamma ε) ^ 2 /
      (tolerance ε) ^ 2) *
    ((Fintype.card J : ℝ) * (Fintype.card N : ℝ) ^ 2 *
      Real.log (1 + 8 * ModelLipschitz.lipschitzConstant (J := J) (N := N)
        (Budget.gamma ε) / tolerance ε) + Real.log (2 / δ))

/-- The explicit sufficient projected-subgradient iteration count. -/
def iterationRequirement (ε : ℝ) : ℝ :=
  4 * ModelLipschitz.lipschitzConstant (J := J) (N := N) (Budget.gamma ε) ^ 2 /
    (tolerance ε) ^ 2

/-- The actual finite-iteration PSD parameter estimator. -/
def fittedParameter {n : ℕ} (R : OrthonormalReferences μ J N)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (sample : Fin n → X) (T : ℕ) : Feasible J N :=
  ModelOptimization.fit R (Budget.gamma ε) (Budget.gamma_pos hε).le
    ((Budget.gamma_le_quarter hε.le hε1).trans (by norm_num)) sample T

/-- The learner's output is an actual certified probability density. -/
def learnedDensity {n : ℕ} (R : OrthonormalReferences μ J N)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (sample : Fin n → X) (T : ℕ) : Density μ :=
  Assembly.paperModel R ε hε hε1 (fittedParameter R ε hε hε1 sample T)

/-- One integrable KL witness makes the KL to every feasible model integrable.

This is independent of concentration and optimization events. Thus the
real-valued KL in the failure event is always the integral of an integrable
function, including for samples outside the high-probability event.
-/
theorem model_kl_integrable_of_witness (R : OrthonormalReferences μ J N)
    (q : Density μ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (href : ∀ j x, 0 < R.reference j x) (hq : ∀ x, 0 < q x)
    (Astar : Feasible J N)
    (hwitness_int : Integrable (fun x => q x *
      Real.log (q x / Assembly.paperModel R ε hε hε1 Astar x)) μ)
    (A : Feasible J N) :
    Integrable (fun x => q x *
      Real.log (q x / Assembly.paperModel R ε hε hε1 A x)) μ := by
  let b := R.envelopeDensity
  let model := Assembly.paperModel R ε hε hε1
  have hmodel (C : Feasible J N) (x : X) : 0 < model C x :=
    Assembly.paperModel_pos R ε hε hε1 C href x
  have hb : ∀ x, 0 < b x := R.envelopeDensity_pos href
  have hloss (C : Feasible J N) :
      Integrable (fun x => q x * relativeLoss (model C) b x) μ :=
    Assembly.paperRisk_integrable R q ε hε hε1 C href
  have heq : (fun x => q x * Real.log (q x / b x)) =
      (fun x => q x * Real.log (q x / model Astar x) -
        q x * relativeLoss (model Astar) b x) := by
    funext x
    rw [log_ratio_decompose (hq x) (hmodel Astar x) (hb x)]
    unfold relativeLoss
    ring
  have hbase : Integrable (fun x => q x * Real.log (q x / b x)) μ := by
    rw [heq]
    exact hwitness_int.sub (hloss Astar)
  exact (kl_integral_eq_relativeRisk_add q (model A) b hq (hmodel A) hb hbase (hloss A)).1

/-- Every actual output has finite KL whenever the fixed class has one finite-KL witness. -/
theorem learnedDensity_kl_integrable_of_witness {n : ℕ}
    (R : OrthonormalReferences μ J N) (q : Density μ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (href : ∀ j x, 0 < R.reference j x) (hq : ∀ x, 0 < q x)
    (Astar : Feasible J N)
    (hwitness_int : Integrable (fun x => q x *
      Real.log (q x / Assembly.paperModel R ε hε hε1 Astar x)) μ)
    (sample : Fin n → X) (T : ℕ) :
    Integrable (fun x => q x *
      Real.log (q x / learnedDensity R ε hε hε1 sample T x)) μ :=
  model_kl_integrable_of_witness R q ε hε hε1 href hq Astar hwitness_int
    (fittedParameter R ε hε hε1 sample T)

/-- From any certified small-KL witness to an actual probabilistic KL/TV guarantee.

The set on the left is measured by outer probability, so this also certifies
the claim without an additional measurability theorem for the exact Hilbert
projection used to define the algorithm.
-/
theorem kl_tv_failure_le_of_witness {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : OrthonormalReferences μ J N) (q : Density μ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (href : ∀ j x, 0 < R.reference j x) (hq : ∀ x, 0 < q x)
    (Astar : Feasible J N)
    (hwitness_int : Integrable (fun x => q x *
      Real.log (q x / Assembly.paperModel R ε hε hε1 Astar x)) μ)
    (hwitness : Distances.kl q (Assembly.paperModel R ε hε hε1 Astar) ≤ ε ^ 2 / 8)
    {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → X)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) = q.toMeasure)
    {δ : ℝ} (hδ : 0 < δ)
    (hsample : sampleRequirement (J := J) (N := N) ε δ ≤ n)
    (T : ℕ) (hT : 0 < T)
    (hiterations : iterationRequirement (J := J) (N := N) ε ≤ T) :
    P.real {ω |
      5 * ε ^ 2 / 16 < Distances.kl q (learnedDensity R ε hε hε1 (fun i => sample i ω) T) ∨
      ε < Distances.tv q (learnedDensity R ε hε hε1 (fun i => sample i ω) T)} ≤ δ := by
  let γ := Budget.gamma ε
  have hγ : 0 < γ := Budget.gamma_pos hε
  have hγ' : γ ≤ 1 / 2 := (Budget.gamma_le_quarter hε.le hε1).trans (by norm_num)
  let empirical (ω : Ω) (A : Feasible J N) :=
    EmpiricalGradient.empiricalRisk R γ hγ.le hγ' (fun i => sample i ω) A
  have hconc : P.real {ω | ∃ A : Feasible J N,
      tolerance ε < |empirical ω A -
        Assembly.populationRisk q (Assembly.paperModel R ε hε hε1 A) R.envelopeDensity|} ≤ δ := by
    have h := ModelConcentration.uniform_model_deviation R q γ hγ hγ' href hn sample
      hindep hmeas hlaw (tolerance_pos hε) hδ hsample
    exact h
  have hbudget : 4 * ModelLipschitz.lipschitzConstant (J := J) (N := N) γ ^ 2 ≤
      (tolerance ε) ^ 2 * (T : ℝ) := by
    have h := (div_le_iff₀ (pow_pos (tolerance_pos hε) 2)).mp hiterations
    simpa only [mul_comm] using h
  have hsub : {ω |
      5 * ε ^ 2 / 16 < Distances.kl q (learnedDensity R ε hε hε1 (fun i => sample i ω) T) ∨
      ε < Distances.tv q (learnedDensity R ε hε hε1 (fun i => sample i ω) T)} ⊆
      {ω | ∃ A : Feasible J N,
        tolerance ε < |empirical ω A -
          Assembly.populationRisk q (Assembly.paperModel R ε hε hε1 A) R.envelopeDensity|} := by
    intro ω hω
    by_contra hbad
    have hdev : ∀ A, |empirical ω A -
        Assembly.populationRisk q (Assembly.paperModel R ε hε hε1 A) R.envelopeDensity| ≤
          ε ^ 2 / 16 := by
      intro A
      apply le_of_not_gt
      intro hA
      exact hbad ⟨A, hA⟩
    have hopt : empirical ω (fittedParameter R ε hε hε1 (fun i => sample i ω) T) ≤
        empirical ω Astar + ε ^ 2 / 16 :=
      ModelOptimization.empirical_optimization_accuracy hn R γ hγ hγ' href
        (fun i => sample i ω) T hT (tolerance ε) (tolerance_pos hε) hbudget Astar
    have hgood := Assembly.learned_density_tv_on_event R q ε hε hε1 href hq Astar
      (fittedParameter R ε hε hε1 (fun i => sample i ω) T) (empirical ω)
      hwitness_int hwitness hdev hopt
    rcases hω with hkl | htv
    · exact (not_lt_of_ge hgood.2.1) hkl
    · exact (not_lt_of_ge hgood.2.2) htv
  exact (measureReal_mono hsub).trans hconc

/-- The total-variation corollary, with the paper's `TV=(1/2)∫|p-q|` convention. -/
theorem tv_failure_le_of_witness {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : OrthonormalReferences μ J N) (q : Density μ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (href : ∀ j x, 0 < R.reference j x) (hq : ∀ x, 0 < q x)
    (Astar : Feasible J N)
    (hwitness_int : Integrable (fun x => q x *
      Real.log (q x / Assembly.paperModel R ε hε hε1 Astar x)) μ)
    (hwitness : Distances.kl q (Assembly.paperModel R ε hε hε1 Astar) ≤ ε ^ 2 / 8)
    {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → X)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) = q.toMeasure)
    {δ : ℝ} (hδ : 0 < δ)
    (hsample : sampleRequirement (J := J) (N := N) ε δ ≤ n)
    (T : ℕ) (hT : 0 < T)
    (hiterations : iterationRequirement (J := J) (N := N) ε ≤ T) :
    P.real {ω | ε < Distances.tv q
      (learnedDensity R ε hε hε1 (fun i => sample i ω) T)} ≤ δ := by
  apply (measureReal_mono (show {ω | ε < Distances.tv q
      (learnedDensity R ε hε hε1 (fun i => sample i ω) T)} ⊆
      {ω | 5 * ε ^ 2 / 16 < Distances.kl q
        (learnedDensity R ε hε hε1 (fun i => sample i ω) T) ∨
        ε < Distances.tv q (learnedDensity R ε hε hε1 (fun i => sample i ω) T)}
      from fun _ h => Or.inr h)).trans
  exact kl_tv_failure_le_of_witness R q ε hε hε1 href hq Astar hwitness_int hwitness
    hn sample hindep hmeas hlaw hδ hsample T hT hiterations

/-- The component-certificate theorem for a finite target mixture.

This constructs the grouped PSD approximation witness internally and then runs
the same learner as above. The remaining approximation and log-moment inputs
are precisely the analytic certificates supplied by the Gaussian/Hermite and
reference-selection stages.
-/
theorem mixture_learner_tv_failure {I Ω : Type*} [Fintype I] [DecidableEq J]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : OrthonormalReferences μ J N)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (g : I → Density μ) (hg : ∀ i x, 0 < g i x)
    (matchRef : I → J) (c : I → N → ℝ)
    (href : ∀ j x, 0 < R.reference j x)
    {ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (happrox : ∀ i, (∫ x, R.reference (matchRef i) x *
      (Witness.expansion (c i) (R.feature (matchRef i) x) -
        Real.sqrt (g i x / R.reference (matchRef i) x)) ^ 2 ∂μ)
          ≤ (Budget.rootTolerance ε L) ^ 2)
    (hlog : ∀ i, Integrable (fun x => g i x *
      LogMixture.positiveLog (g i x / R.reference (matchRef i) x) ^ 2) μ)
    (hmoment : ∀ i, (∫ x, g i x *
      LogMixture.positiveLog (g i x / R.reference (matchRef i) x) ^ 2 ∂μ) ≤ L ^ 2)
    {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → X)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) = (Witness.mixture w hw hsum g).toMeasure)
    {δ : ℝ} (hδ : 0 < δ)
    (hsample : sampleRequirement (J := J) (N := N) ε δ ≤ n)
    (T : ℕ) (hT : 0 < T)
    (hiterations : iterationRequirement (J := J) (N := N) ε ≤ T) :
    P.real {ω | ε < Distances.tv (Witness.mixture w hw hsum g)
      (learnedDensity R ε hε hε1 (fun i => sample i ω) T)} ≤ δ := by
  obtain ⟨Astar, _hblocks, hwitness_int, hwitness⟩ := Assembly.exists_psd_kl_witness
    R w hw hsum g hg matchRef c href hε hε1 hL happrox hlog hmoment
  have hq : ∀ x, 0 < Witness.mixture w hw hsum g x := fun x =>
    LogMixture.weighted_positive_sum w (fun i => g i x) hw hsum (fun i => hg i x)
  exact tv_failure_le_of_witness R (Witness.mixture w hw hsum g) ε hε hε1 href hq
    Astar hwitness_int hwitness hn sample hindep hmeas hlaw hδ hsample T hT hiterations

end GMM.Learner

end

/-! ## Rejection -/
noncomputable section

open MeasureTheory ProbabilityTheory

namespace GMM.Rejection

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def acceptance (q b : Density μ) (M : ℝ) (x : X) : ℝ := q x / (M * b x)

theorem acceptance_bounds (q b : Density μ) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, 0 < b x) (hdom : ∀ x, q x ≤ M * b x) (x : X) :
    0 ≤ acceptance q b M x ∧ acceptance q b M x ≤ 1 := by
  constructor
  · exact div_nonneg (q.nonneg x) (mul_nonneg hM.le (hb x).le)
  · exact (div_le_one (mul_pos hM (hb x))).mpr (hdom x)

/-- The measure obtained by weighting a proposal from `b` by `acceptance`.
Under the positivity and domination hypotheses of `acceptance_bounds`, this
is the subprobability law of an accepted proposal. -/
def acceptedMeasure (q b : Density μ) (M : ℝ) : Measure X :=
  b.toMeasure.withDensity (fun x => ENNReal.ofReal (acceptance q b M x))

/-- The complete accepted law, not only its normalization constant. -/
theorem acceptedMeasure_eq (q b : Density μ) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, 0 < b x) :
    acceptedMeasure q b M = ENNReal.ofReal M⁻¹ • q.toMeasure := by
  have hq := q.integrable.aestronglyMeasurable.aemeasurable
  have hbmeas := b.integrable.aestronglyMeasurable.aemeasurable
  have ha : AEMeasurable (fun x => ENNReal.ofReal (acceptance q b M x)) μ :=
    (hq.div (hbmeas.const_mul M)).ennreal_ofReal
  unfold acceptedMeasure Density.toMeasure
  rw [← withDensity_mul₀ hbmeas.ennreal_ofReal ha,
    ← withDensity_smul' (ENNReal.ofReal M⁻¹) _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (b.nonneg x), ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
  congr 1
  dsimp [acceptance]
  field_simp [(hb x).ne']

/-- Conditioning an accepted proposal gives exactly the target law. -/
theorem normalized_acceptedMeasure (q b : Density μ) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, 0 < b x) :
    ENNReal.ofReal M • acceptedMeasure q b M = q.toMeasure := by
  rw [acceptedMeasure_eq q b hM hb, smul_smul, ← ENNReal.ofReal_mul hM.le,
    mul_inv_cancel₀ hM.ne', ENNReal.ofReal_one, one_smul]

theorem acceptance_probability (q b : Density μ) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, 0 < b x) :
    (acceptedMeasure q b M).real Set.univ = M⁻¹ := by
  rw [acceptedMeasure_eq q b hM hb, measureReal_def]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le)]

theorem average_acceptance (q b : Density μ) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, 0 < b x) :
    (∫ x, acceptance q b M x ∂b.toMeasure) = M⁻¹ := by
  rw [b.integral_toMeasure]
  have hf : (fun x => b x * acceptance q b M x) = fun x => M⁻¹ * q x := by
    funext x
    dsimp [acceptance]
    field_simp [(hb x).ne']
  rw [hf, integral_const_mul, q.mass_one, mul_one]

/-- Distribution of the number of failures preceding acceptance in
independent repeated trials of success probability 1/M. -/
def successProbability (M : ℝ) (hM : 1 ≤ M) : unitInterval :=
  ⟨M⁻¹, inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hM⟩

@[simp] theorem coe_successProbability (M : ℝ) (hM : 1 ≤ M) :
    (successProbability M hM : ℝ) = M⁻¹ := rfl

theorem successProbability_ne_zero (M : ℝ) (hM : 1 ≤ M) :
    successProbability M hM ≠ 0 := by
  intro h
  have he := congrArg (fun p : unitInterval => (p : ℝ)) h
  change M⁻¹ = 0 at he
  have : M ≠ 0 := by linarith
  exact inv_ne_zero this he

/-- The full geometric series for expected proposals, including the accepted one. -/
theorem hasSum_proposalCount (M : ℝ) (hM : 1 ≤ M) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((1 - M⁻¹) ^ n * M⁻¹)) M := by
  have hM0 : 0 < M := by linarith
  have hr0 : 0 ≤ 1 - M⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hM)
  have hr1 : 1 - M⁻¹ < 1 := by have := inv_pos.mpr hM0; linarith
  have hr : ‖1 - M⁻¹‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
    (hasSum_geometric_of_lt_one hr0 hr1)).mul_right M⁻¹
  convert hs using 1
  · funext n
    ring
  · simp only [sub_sub_cancel]
    field_simp
    ring

theorem proposalCount_integrable (M : ℝ) (hM : 1 ≤ M) :
    Integrable (fun n : ℕ => (n : ℝ) + 1) (geometricMeasure (successProbability M hM)) := by
  rw [integrable_geometricMeasure_iff (successProbability_ne_zero M hM)]
  have h := (hasSum_proposalCount M hM).summable
  convert h using 1
  funext n
  simp only [coe_successProbability, Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  ring

/-- Expected proposals are exactly M, rather than merely bounded by M. -/
theorem geometric_proposalCount_expectation (M : ℝ) (hM : 1 ≤ M) :
    (∫ n : ℕ, (n : ℝ) + 1 ∂geometricMeasure (successProbability M hM)) = M := by
  rw [integral_geometricMeasure' (successProbability_ne_zero M hM)
    (proposalCount_integrable M hM)]
  simpa only [smul_eq_mul, coe_successProbability, mul_comm] using
    (hasSum_proposalCount M hM).tsum_eq

/-- Fixed cost c per proposal scales the expected total cost by exactly M. -/
theorem expected_trial_cost (M c : ℝ) (hM : 1 ≤ M) :
    (∫ n : ℕ, c * ((n : ℝ) + 1) ∂geometricMeasure (successProbability M hM)) = M * c := by
  rw [integral_const_mul, geometric_proposalCount_expectation M hM]
  ring

/-- The manuscript's stated per-trial evaluation cost has an extra J after
the JN expected proposals are multiplied in. This is an exact cost identity. -/
theorem expanded_model_cost (J N proposalCost evaluationCost : ℝ) :
    (J * N) * (proposalCost + J * evaluationCost) =
      J * N * proposalCost + J ^ 2 * N * evaluationCost := by ring

end GMM.Rejection

end

/-! ## GaussianRotation -/
noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace GMM.GaussianRotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def PreservesSquares (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ x, (∑ i, (O x i) ^ 2) = ∑ i, x i ^ 2

omit [DecidableEq ι] in
theorem log_standardDensity (x : ι → ℝ) :
    Real.log (TensorHermite.standardDensity x) =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) - (∑ i, x i ^ 2) / 2 := by
  change Real.log (∏ i, gaussianPDFReal 0 1 (x i)) = _
  rw [Real.log_prod (fun i _ => (gaussianPDFReal_pos 0 1 (x i) (by simp)).ne')]
  simp_rw [GaussianEnergy.log_pdf 0 1 (by simp)]
  simp only [NNReal.coe_one, Real.log_one, add_zero, sub_zero, mul_one]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- Orthogonal coordinate changes preserve the actual standard Gaussian PDF. -/
theorem standardDensity_invariant (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hO : PreservesSquares O) (x : ι → ℝ) :
    TensorHermite.standardDensity (O x) = TensorHermite.standardDensity x := by
  apply Real.log_injOn_pos (TensorHermite.standardDensity_pos _) (TensorHermite.standardDensity_pos _)
  rw [log_standardDensity, log_standardDensity, hO x]

omit [DecidableEq ι] in
/-- The Jacobian modulus of an orthogonal equivalence is one, derived
using normalization and the invariant Gaussian density. -/
theorem jacobian_eq_one (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (hO : PreservesSquares O) :
    AffineHermite.jacobian O = 1 := by
  have hf : (fun x => AffineHermite.gaussianDensity O 0 x) =
      fun x => AffineHermite.jacobian O * TensorHermite.standardDensity x := by
    funext x
    rw [AffineHermite.gaussianDensity_formula]
    simp only [sub_zero]
    exact congrArg (AffineHermite.jacobian O * ·) (standardDensity_invariant O hO x)
  have hm := (AffineHermite.gaussianDensity O 0).mass_one
  rw [hf, integral_const_mul, TensorHermite.standardDensity.mass_one, mul_one] at hm
  exact hm

omit [DecidableEq ι] in
theorem map_volume (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (hO : PreservesSquares O) :
    (volume : Measure (ι → ℝ)).map O = volume := by
  have he : (AffineHermite.whitening O 0 : (ι → ℝ) → (ι → ℝ)) = O := by
    funext x
    simp
  have h := AffineHermite.map_whitening O 0
  rw [he, jacobian_eq_one O hO] at h
  simpa using h

omit [DecidableEq ι] in
theorem integral_comp_rotation (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hO : PreservesSquares O) (f : (ι → ℝ) → ℝ) :
    (∫ x, f (O x)) = ∫ x, f x := by
  have he : (AffineHermite.whitening O 0 : (ι → ℝ) → (ι → ℝ)) = O := by
    funext x
    simp
  have h := integral_map_equiv (μ := (volume : Measure (ι → ℝ)))
    (AffineHermite.whitening O 0) f
  rw [he, map_volume O hO] at h
  exact h.symm

omit [DecidableEq ι] in
/-- A square-root approximation transports through any orthogonal change
of coordinates without changing the exact weighted error. -/
theorem root_error_rotation (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hO : PreservesSquares O) (p g : (ι → ℝ) → ℝ) :
    (∫ x, TensorHermite.standardDensity x *
      (p (O x) - Real.sqrt (g (O x) / TensorHermite.standardDensity x)) ^ 2) =
    (∫ x, TensorHermite.standardDensity x *
      (p x - Real.sqrt (g x / TensorHermite.standardDensity x)) ^ 2) := by
  have hf : (fun x => TensorHermite.standardDensity x *
      (p (O x) - Real.sqrt (g (O x) / TensorHermite.standardDensity x)) ^ 2) =
      (fun x => TensorHermite.standardDensity (O x) *
      (p (O x) - Real.sqrt (g (O x) / TensorHermite.standardDensity (O x))) ^ 2) := by
    funext x
    rw [standardDensity_invariant O hO x]
  rw [hf]
  exact integral_comp_rotation O hO (fun x => TensorHermite.standardDensity x *
    (p x - Real.sqrt (g x / TensorHermite.standardDensity x)) ^ 2)

/-- A real unitary matrix as an ordinary linear equivalence. -/
def unitaryEquiv (U : Matrix.unitaryGroup ι ℝ) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun := Matrix.mulVec (U : Matrix ι ι ℝ)
  invFun := Matrix.mulVec (star (U : Matrix ι ι ℝ))
  left_inv x := by rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  right_inv x := by
    rw [Matrix.mulVec_mulVec, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add _ _ _
  map_smul' r x := Matrix.mulVec_smul _ _ _

theorem unitaryEquiv_preservesSquares (U : Matrix.unitaryGroup ι ℝ) :
    PreservesSquares (unitaryEquiv U) := by
  intro x
  change (∑ i, ((U : Matrix ι ι ℝ).mulVec x i) ^ 2) = _
  have hstar : (star (U : Matrix ι ι ℝ)) = (U : Matrix ι ι ℝ).transpose := by
    simp [Matrix.star_eq_conjTranspose]
  calc
    (∑ i, ((U : Matrix ι ι ℝ).mulVec x i) ^ 2) =
        ((U : Matrix ι ι ℝ).mulVec x) ⬝ᵥ ((U : Matrix ι ι ℝ).mulVec x) := by
      simp only [dotProduct, pow_two]
    _ = x ⬝ᵥ ((star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)).mulVec x) := by
      conv_rhs => rw [← Matrix.mulVec_mulVec, hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ i, x i ^ 2 := by
      rw [Unitary.coe_star_mul_self, Matrix.one_mulVec]
      simp only [dotProduct, pow_two]

end GMM.GaussianRotation

end

/-! ## HermitePolynomialSpan -/
/-!
# Polynomial span of the total-degree Hermite features

The normalized univariate Hermite polynomials form a polynomial sequence.
The degree-bounded univariate spanning theorem and finite products then prove
that every multivariate polynomial of total degree at most `D` has an exact
expansion in the existing `TensorHermite.Index ι D` features. No basis or
rotation-invariance hypothesis is supplied by the caller.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace GMM.HermitePolynomialSpan

open HermiteGaussian TensorHermite

/-- Exact degree of each normalized probabilists' Hermite polynomial. -/
theorem normalizedHe_degree (n : ℕ) : (normalizedHe n).degree = n := by
  rw [normalizedHe, Polynomial.degree_C_mul (inv_ne_zero (factorial_sqrt_pos n).ne'),
    he_eq_map_hermite, Polynomial.degree_map_eq_of_injective (Int.cast_injective),
    Polynomial.degree_hermite]

/-- The actual normalized Hermite polynomial sequence. -/
def normalizedSequence : Polynomial.Sequence ℝ where
  elems' := normalizedHe
  degree_eq' := normalizedHe_degree

theorem normalizedSequence_leadingCoeff_unit (n : ℕ) :
    IsUnit (normalizedSequence n).leadingCoeff :=
  isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (normalizedSequence.ne_zero n))

/-- Every univariate monomial has a Hermite expansion using no higher degree. -/
theorem monomial_expansion (n : ℕ) :
    ∃ c : Fin (n + 1) → ℝ, ∀ x : ℝ,
      x ^ n = ∑ k, c k * (normalizedHe k.val).eval x := by
  have heq : normalizedSequence '' Set.Iic n =
      Set.range (fun k : Fin (n + 1) => normalizedHe k.val) := by
    ext p
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, Nat.le_of_lt_succ k.is_lt, rfl⟩
  have hm : (Polynomial.X : Polynomial ℝ) ^ n ∈ Polynomial.degreeLE ℝ n := by
    simp only [Polynomial.mem_degreeLE, Polynomial.degree_X_pow, le_refl]
  rw [← normalizedSequence.span_degreeLE (fun k _ => normalizedSequence_leadingCoeff_unit k), heq] at hm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  refine ⟨c, fun x => ?_⟩
  have h := congrArg (fun p : Polynomial ℝ => p.eval x) hc
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul] using h.symm

variable {ι : Type*} [Fintype ι]

/-- The actual finite feature span as a submodule of real-valued functions. -/
def featureSpan (D : ℕ) : Submodule ℝ ((ι → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range (fun a : Index ι D => tensor (degrees a)))

/-- Embed an arbitrary natural multi-index satisfying the total-degree bound
into the existing finite feature index type. -/
def indexOfDegrees (a : ι → ℕ) (D : ℕ) (ha : ∑ i, a i ≤ D) : Index ι D := by
  refine ⟨fun i => ⟨a i, Nat.lt_succ_of_le ?_⟩, ha⟩
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha

@[simp] theorem degrees_indexOfDegrees (a : ι → ℕ) (D : ℕ) (ha : ∑ i, a i ≤ D) :
    degrees (indexOfDegrees a D ha) = a := rfl

theorem tensor_mem_featureSpan (D : ℕ) (a : ι → ℕ) (ha : ∑ i, a i ≤ D) :
    tensor a ∈ featureSpan (ι := ι) D := by
  exact Submodule.subset_span ⟨indexOfDegrees a D ha, rfl⟩

/-- Every multivariate monomial lies in the feature span of its total degree. -/
theorem monomial_mem_featureSpan (D : ℕ) (a : ι → ℕ) (ha : ∑ i, a i ≤ D) :
    (fun x : ι → ℝ => ∏ i, x i ^ a i) ∈ featureSpan (ι := ι) D := by
  classical
  choose c hc using fun i => monomial_expansion (a i)
  have hexp : (fun x : ι → ℝ => ∏ i, x i ^ a i) =
      ∑ k : (∀ i, Fin (a i + 1)), (∏ i, c i (k i)) • tensor (fun i => (k i).val) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hc]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [tensor, Finset.prod_mul_distrib]
  rw [hexp]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  exact tensor_mem_featureSpan D (fun i => (k i).val)
    ((Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (k i).is_lt).trans ha)

/-- Evaluation of any multivariate polynomial of total degree at most `D`
lies in the actual finite Hermite feature span. -/
theorem eval_mem_featureSpan (p : MvPolynomial ι ℝ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    (fun x : ι → ℝ => MvPolynomial.eval x p) ∈ featureSpan (ι := ι) D := by
  classical
  have he : (fun x : ι → ℝ => MvPolynomial.eval x p) =
      ∑ a ∈ p.support, (p.coeff a) • (fun x : ι → ℝ => ∏ i, x i ^ a i) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_eq']
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  apply monomial_mem_featureSpan
  have hd := MvPolynomial.le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (by intro; rfl)] at hd
  exact hd.trans hp

/-- Exact finite Hermite expansion, in the same total-degree feature system
used by the PSD learner. -/
theorem exists_tensor_coefficients_of_totalDegree_le
    (p : MvPolynomial ι ℝ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    ∃ c : Index ι D → ℝ, ∀ x : ι → ℝ,
      MvPolynomial.eval x p = ∑ a, c a * tensor (degrees a) x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (eval_mem_featureSpan p D hp)
  refine ⟨c, fun x => ?_⟩
  have h := congrFun hc x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm

omit [Fintype ι] in
/-- Substitution of polynomials of degree at most one never increases total
degree. This includes arbitrary linear substitutions, not just rotations. -/
theorem totalDegree_aeval_le {κ : Type*} (q : ι → MvPolynomial κ ℝ)
    (hq : ∀ i, (q i).totalDegree ≤ 1) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.aeval q p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  calc
    _ ≤ (a.prod fun i n => q i ^ n).totalDegree := by
      simpa only [MvPolynomial.totalDegree_C, zero_add] using
        MvPolynomial.totalDegree_mul (MvPolynomial.C (p.coeff a)) (a.prod fun i n => q i ^ n)
    _ ≤ ∑ i ∈ a.support, (q i ^ a i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i := by
      apply Finset.sum_le_sum
      intro i _
      exact (MvPolynomial.totalDegree_pow (q i) (a i)).trans
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a i) (hq i))
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree ha

/-- A linear coordinate form as an actual multivariate polynomial. -/
def linearPolynomial (L : Matrix ι ι ℝ) (i : ι) : MvPolynomial ι ℝ :=
  ∑ j, MvPolynomial.C (L i j) * MvPolynomial.X j

theorem linearPolynomial_totalDegree (L : Matrix ι ι ℝ) (i : ι) :
    (linearPolynomial L i).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using
    MvPolynomial.totalDegree_mul (MvPolynomial.C (L i j)) (MvPolynomial.X j)

theorem linearPolynomial_eval (L : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) :
    MvPolynomial.eval x (linearPolynomial L i) = L.mulVec x i := by
  simp [linearPolynomial, Matrix.mulVec, dotProduct]

/-- The actual substitution `x ↦ Lx` on multivariate polynomials. -/
def linearSubstitute (L : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.aeval (linearPolynomial L) p

theorem linearSubstitute_totalDegree (L : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) :
    (linearSubstitute L p).totalDegree ≤ p.totalDegree :=
  totalDegree_aeval_le (linearPolynomial L) (linearPolynomial_totalDegree L) p

theorem linearSubstitute_eval (L : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (linearSubstitute L p) = MvPolynomial.eval (L.mulVec x) p := by
  change (MvPolynomial.aeval x) (MvPolynomial.aeval (linearPolynomial L) p) = _
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i => (MvPolynomial.aeval x) (linearPolynomial L i)) = L.mulVec x := by
    funext i
    exact linearPolynomial_eval L i x
  rw [he]
  rfl

/-- Degree control for evaluating a univariate polynomial at a degree-one
multivariate polynomial. -/
theorem totalDegree_polynomial_aeval_le {κ : Type*} (q : MvPolynomial κ ℝ)
    (hq : q.totalDegree ≤ 1) (p : Polynomial ℝ) :
    (Polynomial.aeval q p).totalDegree ≤ p.natDegree := by
  classical
  rw [Polynomial.aeval_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  calc
    _ ≤ (q ^ k).totalDegree := MvPolynomial.totalDegree_smul_le _ _
    _ ≤ k * q.totalDegree := MvPolynomial.totalDegree_pow q k
    _ ≤ k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hq
    _ ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)

/-- Each tensor Hermite feature encoded as an actual multivariate polynomial. -/
def tensorPolynomial (a : ι → ℕ) : MvPolynomial ι ℝ :=
  ∏ i, Polynomial.aeval (MvPolynomial.X i) (normalizedHe (a i))

theorem tensorPolynomial_totalDegree (a : ι → ℕ) :
    (tensorPolynomial a).totalDegree ≤ ∑ i, a i := by
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h := totalDegree_polynomial_aeval_le (MvPolynomial.X i : MvPolynomial ι ℝ)
    (by simp) (normalizedHe (a i))
  have hd : (normalizedHe (a i)).natDegree = a i :=
    Polynomial.natDegree_eq_of_degree_eq_some (normalizedHe_degree (a i))
  simpa only [hd] using h

theorem tensorPolynomial_eval (a : ι → ℕ) (x : ι → ℝ) :
    MvPolynomial.eval x (tensorPolynomial a) = tensor a x := by
  change (MvPolynomial.aeval x) (tensorPolynomial a) = _
  simp only [tensorPolynomial, map_prod, tensor]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] using
    (Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) (MvPolynomial.X i) (normalizedHe (a i))).symm

/-- A finite Hermite expansion encoded as one multivariate polynomial. -/
def expansionPolynomial (D : ℕ) (c : Index ι D → ℝ) : MvPolynomial ι ℝ :=
  ∑ a, c a • tensorPolynomial (degrees a)

theorem expansionPolynomial_totalDegree (D : ℕ) (c : Index ι D → ℝ) :
    (expansionPolynomial D c).totalDegree ≤ D := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    ((tensorPolynomial_totalDegree (degrees a)).trans (total_degree_le a))

theorem expansionPolynomial_eval (D : ℕ) (c : Index ι D → ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (expansionPolynomial D c) = ∑ a, c a * tensor (degrees a) x := by
  change (MvPolynomial.aeval x) (expansionPolynomial D c) = _
  simp only [expansionPolynomial, map_sum, map_smul, smul_eq_mul]
  simp only [MvPolynomial.aeval_eq_eval, tensorPolynomial_eval]

/-- An arbitrary linear change of variables preserves the total-degree
Hermite feature space, with an exact finite coefficient representation.
In particular this discharges polynomial-span invariance under rotation. -/
theorem linear_transform_expansion (L : Matrix ι ι ℝ) (D : ℕ) (c : Index ι D → ℝ) :
    ∃ b : Index ι D → ℝ, ∀ x : ι → ℝ,
      (∑ a, c a * tensor (degrees a) (L.mulVec x)) =
        ∑ a, b a * tensor (degrees a) x := by
  obtain ⟨b, hb⟩ := exists_tensor_coefficients_of_totalDegree_le
    (linearSubstitute L (expansionPolynomial D c)) D
    ((linearSubstitute_totalDegree L _).trans (expansionPolynomial_totalDegree D c))
  refine ⟨b, fun x => ?_⟩
  simpa only [linearSubstitute_eval, expansionPolynomial_eval] using hb x

end GMM.HermitePolynomialSpan

end

/-! ## TensorApproximation -/
/-!
# Total-degree Hermite approximation of product targets

The tensor coefficient and Parseval identities are proved from the actual
Gaussian product integrals and the complete univariate Hermite basis. Weighted
energies are multiplied only after deriving summability of the tensor family.
No completeness hypothesis for a multivariate basis is required.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GMM.TensorApproximation

universe u

/-- A finite product of genuinely summable nonnegative families has the
expected sum over all coordinate choices. -/
theorem hasSum_fintype_product_nonneg (ι : Type u) [Fintype ι] :
    ∀ (f : ι → ℕ → ℝ) (a : ι → ℝ),
      (∀ i n, 0 ≤ f i n) → (∀ i, HasSum (f i) (a i)) →
      HasSum (fun n : ι → ℕ => ∏ i, f i (n i)) (∏ i, a i) := by
  classical
  intro f a hf hsum
  have hi (i : ι) : Integrable (f i) (Measure.count : Measure ℕ) := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf i _)] using (hsum i).summable
  have hpi : Measure.pi (fun _ : ι => (Measure.count : Measure ℕ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro n
    simp
  have hip := Integrable.fintype_prod hi
  rw [hpi] at hip
  have hprod0 (n : ι → ℕ) : 0 ≤ ∏ i, f i (n i) :=
    Finset.prod_nonneg fun i _ => hf i (n i)
  have hs : Summable (fun n : ι → ℕ => ∏ i, f i (n i)) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hprod0 _)] using integrable_count_iff.mp hip
  apply hs.hasSum_iff.mpr
  calc
    _ = ∫ n : ι → ℕ, ∏ i, f i (n i) ∂Measure.count := by
      simpa [Measure.real] using (integral_countable hip).symm
    _ = ∏ i, ∫ n, f i n ∂Measure.count := by
      rw [← hpi]
      exact integral_fintype_prod_eq_prod _
    _ = ∏ i, a i := by
      apply Finset.prod_congr rfl
      intro i _
      simpa [Measure.real] using (integral_countable (hi i)).trans (by
        simpa [Measure.real] using (hsum i).tsum_eq)

variable {ι : Type*} [Fintype ι]

/-- A product target, with one real coordinate function per dimension. -/
def product (f : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ := ∏ i, f i (x i)

/-- Gaussian Fubini for the actual density-defined reference measures. -/
theorem integral_product (f : ι → ℝ → ℝ) :
    (∫ x, product f x ∂(TensorHermite.standardDensity (ι := ι)).toMeasure) =
      ∏ i, ∫ x, f i x ∂HermiteGaussian.standardDensity.toMeasure := by
  simp_rw [Density.integral_toMeasure]
  simp only [product, TensorHermite.standardDensity, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => HermiteGaussian.phi x * f i x)]
  rfl

/-- Integrability of a tensor product follows from the scalar integrability certificates. -/
theorem product_integrable (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) HermiteGaussian.standardDensity.toMeasure) :
    Integrable (product f) (TensorHermite.standardDensity (ι := ι)).toMeasure := by
  apply (TensorHermite.standardDensity.integrable_toMeasure_iff _).mpr
  simp only [product, TensorHermite.standardDensity, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod fun i =>
    (HermiteGaussian.standardDensity.integrable_toMeasure_iff _).mp (hf i)

/-- Every product of scalar Gaussian L² functions is genuinely in tensor Gaussian L². -/
theorem product_memLp (f : ι → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 HermiteGaussian.standardDensity.toMeasure) :
    MemLp (product f) 2 (TensorHermite.standardDensity (ι := ι)).toMeasure := by
  have hi : Integrable (product f) (TensorHermite.standardDensity (ι := ι)).toMeasure :=
    product_integrable f (fun i => (hf i).integrable (by norm_num))
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  have hs := product_integrable (fun i x => f i x ^ 2) (fun i => (hf i).integrable_sq)
  convert hs using 1
  funext x
  exact (Finset.prod_pow Finset.univ 2 (fun i => f i (x i))).symm

theorem integral_product_sq (f : ι → ℝ → ℝ) :
    (∫ x, product f x ^ 2 ∂(TensorHermite.standardDensity (ι := ι)).toMeasure) =
      ∏ i, ∫ x, f i x ^ 2 ∂HermiteGaussian.standardDensity.toMeasure := by
  calc
    _ = ∫ x, product (fun i y => f i y ^ 2) x
        ∂(TensorHermite.standardDensity (ι := ι)).toMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (Finset.prod_pow Finset.univ 2 (fun i => f i (x i))).symm
    _ = _ := integral_product _

theorem tensor_memLp (a : ι → ℕ) :
    MemLp (TensorHermite.tensor a) 2 (TensorHermite.standardDensity (ι := ι)).toMeasure :=
  product_memLp (fun i x => (HermiteGaussian.normalizedHe (a i)).eval x)
    (fun _i => HermiteApproximation.polynomial_memLp _)

/-- Actual tensor Hermites as vectors in the actual Gaussian L² space. -/
def tensorVector (a : ι → ℕ) : Lp ℝ 2 (TensorHermite.standardDensity (ι := ι)).toMeasure :=
  (tensor_memLp a).toLp (TensorHermite.tensor a)

theorem tensorVector_ae (a : ι → ℕ) :
    tensorVector a =ᵐ[(TensorHermite.standardDensity (ι := ι)).toMeasure] TensorHermite.tensor a :=
  (tensor_memLp a).coeFn_toLp

theorem tensorVector_orthonormal : Orthonormal ℝ (tensorVector (ι := ι)) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [L2.inner_def]
  calc
    _ = ∫ x, TensorHermite.tensor a x * TensorHermite.tensor b x
        ∂(TensorHermite.standardDensity (ι := ι)).toMeasure := by
      apply integral_congr_ae
      filter_upwards [tensorVector_ae a, tensorVector_ae b] with x ha hb
      simp [ha, hb, mul_comm]
    _ = ∫ x, TensorHermite.standardDensity x * TensorHermite.tensor a x *
        TensorHermite.tensor b x := by
      rw [Density.integral_toMeasure]
      congr 1
      funext x
      ring
    _ = if a = b then 1 else 0 := TensorHermite.tensor_products_integral a b

/-- Tensor coefficients are genuine Gaussian L² inner products. -/
def coefficient (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (TensorHermite.standardDensity (ι := ι)).toMeasure) (a : ι → ℕ) : ℝ :=
  inner ℝ (tensorVector a) (hf.toLp f)

theorem coefficient_eq_integral (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (TensorHermite.standardDensity (ι := ι)).toMeasure) (a : ι → ℕ) :
    coefficient f hf a = ∫ x, TensorHermite.tensor a x * f x
      ∂(TensorHermite.standardDensity (ι := ι)).toMeasure := by
  rw [coefficient, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tensorVector_ae a, hf.coeFn_toLp] with x ha hfx
  simp [ha, hfx, mul_comm]

/-- Actual tensor coefficients factor into actual scalar Hermite coefficients. -/
theorem coefficient_product (f : ι → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 HermiteGaussian.standardDensity.toMeasure) (a : ι → ℕ) :
    coefficient (product f) (product_memLp f hf) a =
      ∏ i, HermiteApproximation.coefficient (f i) (hf i) (a i) := by
  rw [coefficient_eq_integral]
  simp only [TensorHermite.tensor, product, ← Finset.prod_mul_distrib]
  rw [show (fun x => ∏ i, (HermiteGaussian.normalizedHe (a i)).eval (x i) * f i (x i)) =
    product (fun i y => (HermiteGaussian.normalizedHe (a i)).eval y * f i y) from rfl,
    integral_product]
  simp only [HermiteApproximation.coefficient_eq_integral]

/-- Parseval for a product target is derived from genuine univariate Parseval
and the Gaussian product integral. -/
theorem product_parseval (f : ι → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 HermiteGaussian.standardDensity.toMeasure) :
    HasSum (fun a => coefficient (product f) (product_memLp f hf) a ^ 2)
      (∫ x, product f x ^ 2 ∂(TensorHermite.standardDensity (ι := ι)).toMeasure) := by
  have h := hasSum_fintype_product_nonneg ι
    (fun i n => HermiteApproximation.coefficient (f i) (hf i) n ^ 2)
    (fun i => ∫ x, f i x ^ 2 ∂HermiteGaussian.standardDensity.toMeasure)
    (fun _ _ => sq_nonneg _) (fun i => HermiteApproximation.hermite_parseval (f i) (hf i))
  rw [integral_product_sq]
  convert h using 1
  funext a
  rw [coefficient_product]
  exact (Finset.prod_pow Finset.univ 2 _).symm

/-- Tensor weighted-energy summability and its exact value follow from the
scalar weighted-energy identities. -/
theorem product_weighted_energy (f : ι → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 HermiteGaussian.standardDensity.toMeasure)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (E : ι → ℝ)
    (hE : ∀ i, HasSum
      (fun n => ρ ^ n * HermiteApproximation.coefficient (f i) (hf i) n ^ 2) (E i)) :
    HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) *
      coefficient (product f) (product_memLp f hf) a ^ 2) (∏ i, E i) := by
  have h := hasSum_fintype_product_nonneg ι
    (fun i n => ρ ^ n * HermiteApproximation.coefficient (f i) (hf i) n ^ 2) E
    (fun i n => mul_nonneg (pow_nonneg hρ n) (sq_nonneg _)) hE
  convert h using 1
  funext a
  rw [coefficient_product, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow]

/-- The exact finite set of multi-indices with total degree at most `D`. -/
def degreeIndices (D : ℕ) : Finset (ι → ℕ) :=
  (Finset.univ : Finset (TensorHermite.Index ι D)).map
    ⟨TensorHermite.degrees, TensorHermite.degrees_injective⟩

theorem mem_degreeIndices_iff (D : ℕ) (a : ι → ℕ) :
    a ∈ degreeIndices D ↔ (∑ i, a i) ≤ D := by
  classical
  dsimp only [degreeIndices]
  constructor
  · intro ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    exact b.property
  · intro ha
    let b : TensorHermite.Index ι D := ⟨fun i => ⟨a i, by
      apply Nat.lt_succ_of_le
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha⟩, ha⟩
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩

/-- The explicit finite Hermite sum, using total degree rather than a tensor cutoff. -/
def truncation (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (TensorHermite.standardDensity (ι := ι)).toMeasure) (D : ℕ)
    (x : ι → ℝ) : ℝ :=
  ∑ a ∈ degreeIndices D, coefficient f hf a * TensorHermite.tensor a x

theorem truncation_memLp (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (TensorHermite.standardDensity (ι := ι)).toMeasure) (D : ℕ) :
    MemLp (truncation f hf D) 2 (TensorHermite.standardDensity (ι := ι)).toMeasure :=
  memLp_finsetSum _ (fun a _ => (tensor_memLp a).const_mul (coefficient f hf a))

theorem truncation_toLp (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (TensorHermite.standardDensity (ι := ι)).toMeasure) (D : ℕ) :
    (truncation_memLp f hf D).toLp (truncation f hf D) =
      HermiteApproximation.projection tensorVector (hf.toLp f) (degreeIndices D) := by
  apply Lp.ext
  refine (truncation_memLp f hf D).coeFn_toLp.trans ?_
  have hsum : HermiteApproximation.projection tensorVector (hf.toLp f) (degreeIndices D)
      =ᵐ[(TensorHermite.standardDensity (ι := ι)).toMeasure] truncation f hf D := by
    unfold HermiteApproximation.projection
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hterm : ∀ a ∈ degreeIndices D,
        (inner ℝ (tensorVector a) (hf.toLp f) • tensorVector a :
          Lp ℝ 2 (TensorHermite.standardDensity (ι := ι)).toMeasure)
          =ᵐ[(TensorHermite.standardDensity (ι := ι)).toMeasure]
            (fun x => coefficient f hf a * TensorHermite.tensor a x) := by
      intro a _
      filter_upwards [Lp.coeFn_smul (coefficient f hf a) (tensorVector a), tensorVector_ae a]
        with x hs ha
      simpa only [Pi.smul_apply, smul_eq_mul, ha, coefficient] using hs
    filter_upwards [eventuallyEq_sum hterm] with x hx
    simpa only [Finset.sum_apply, truncation] using hx
  exact hsum.symm

theorem integral_truncation_error_eq (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (TensorHermite.standardDensity (ι := ι)).toMeasure) (D : ℕ) :
    (∫ x, (f x - truncation f hf D x) ^ 2
      ∂(TensorHermite.standardDensity (ι := ι)).toMeasure) =
      ‖hf.toLp f - HermiteApproximation.projection tensorVector (hf.toLp f) (degreeIndices D)‖ ^ 2 := by
  rw [SquareRoot.integral_sub_sq_eq_norm hf (truncation_memLp f hf D), truncation_toLp]

/-- The actual total-degree residual is bounded by the product weighted energy. -/
theorem product_truncation_error (f : ι → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 HermiteGaussian.standardDensity.toMeasure) (D : ℕ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (E : ι → ℝ)
    (hE : ∀ i, HasSum
      (fun n => ρ ^ n * HermiteApproximation.coefficient (f i) (hf i) n ^ 2) (E i)) :
    (∫ x, (product f x - truncation (product f) (product_memLp f hf) D x) ^ 2
      ∂(TensorHermite.standardDensity (ι := ι)).toMeasure) ≤
      (∏ i, E i) / ρ ^ (D + 1) := by
  rw [integral_truncation_error_eq]
  have hp := product_parseval f hf
  rw [← SquareRoot.norm_toLp_sq_eq_integral (product_memLp f hf)] at hp
  have hw := product_weighted_energy f hf (le_trans zero_le_one hρ) E hE
  apply HermiteApproximation.weighted_projection_error_of_parseval tensorVector
    tensorVector_orthonormal ((product_memLp f hf).toLp (product f)) hp
    (fun a => ∑ i, a i) D (degreeIndices D) _ hρ hw.summable hw.tsum_eq.le
  intro a ha
  exact Nat.succ_le_of_lt (lt_of_not_ge (fun h => ha ((mem_degreeIndices_iff D a).mpr h)))

/-- Coefficients in precisely the finite feature index used by the PSD learner. -/
def coefficients (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (TensorHermite.standardDensity (ι := ι)).toMeasure) (D : ℕ)
    (a : TensorHermite.Index ι D) : ℝ := coefficient f hf (TensorHermite.degrees a)

theorem truncation_eq_expansion (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (TensorHermite.standardDensity (ι := ι)).toMeasure) (D : ℕ) (x : ι → ℝ) :
    truncation f hf D x = Witness.expansion (coefficients f hf D)
      (fun a => TensorHermite.tensor (TensorHermite.degrees a) x) := by
  simp only [truncation, degreeIndices, Finset.sum_map, Witness.expansion, coefficients,
    Function.Embedding.coeFn_mk]

/-- A concrete coefficient vector with the reference-weighted error required
by the PSD witness construction. -/
theorem product_feature_approximation (f : ι → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 HermiteGaussian.standardDensity.toMeasure) (D : ℕ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (E : ι → ℝ)
    (hE : ∀ i, HasSum
      (fun n => ρ ^ n * HermiteApproximation.coefficient (f i) (hf i) n ^ 2) (E i)) :
    ∃ c : TensorHermite.Index ι D → ℝ,
      (∫ x, TensorHermite.standardDensity x *
        (Witness.expansion c (fun a => TensorHermite.tensor (TensorHermite.degrees a) x) -
          product f x) ^ 2) ≤ (∏ i, E i) / ρ ^ (D + 1) := by
  refine ⟨coefficients (product f) (product_memLp f hf) D, ?_⟩
  have h := product_truncation_error f hf D hρ E hE
  rw [Density.integral_toMeasure] at h
  convert h using 1
  congr 1
  funext x
  rw [truncation_eq_expansion]
  ring

/-- The product of the actual scalar Gaussian square-root ratios is exactly
the multivariate diagonal Gaussian square-root ratio. -/
theorem diagonal_rootRatio_product (m : ι → ℝ) (θ : ι → ℝ≥0) (x : ι → ℝ) :
    product (fun i => GaussianHermite.rootRatio (m i) (θ i)) x =
      Real.sqrt (RelativeGaussian.diagonalPDF m θ x / TensorHermite.standardDensity x) := by
  change (∏ i, Real.sqrt (gaussianPDFReal (m i) (θ i) (x i) / gaussianPDFReal 0 1 (x i))) =
    Real.sqrt ((∏ i, gaussianPDFReal (m i) (θ i) (x i)) /
      ∏ i, gaussianPDFReal 0 1 (x i))
  rw [← Finset.prod_div_distrib]
  exact (Real.sqrt_prod Finset.univ (fun i _ =>
    div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))).symm

/-- Exact convergent tensor weighted energy for an actual diagonal Gaussian
square-root ratio, with no coefficient-identity or completeness hypothesis. -/
theorem diagonal_weighted_hasSum (m : ι → ℝ) (θ : ι → ℝ≥0) (hθ : ∀ i, θ i ≠ 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdom : ∀ i, |ρ * GaussianEnergyNormalization.cayley (θ i : ℝ)| < 1) :
    HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) *
      coefficient (product (fun i => GaussianHermite.rootRatio (m i) (θ i)))
        (product_memLp _ (fun i => GaussianHermite.rootRatio_memLp (m i) (θ i) (hθ i))) a ^ 2)
      (Real.exp (∑ i, (GaussianEnergyNormalization.logEnergy ρ (θ i : ℝ) (m i) -
        GaussianEnergyNormalization.logEnergy 1 (θ i : ℝ) (m i)))) := by
  have h := product_weighted_energy (fun i => GaussianHermite.rootRatio (m i) (θ i))
    (fun i => GaussianHermite.rootRatio_memLp (m i) (θ i) (hθ i)) hρ
    (fun i => Real.exp (GaussianEnergyNormalization.logEnergy ρ (θ i : ℝ) (m i) -
      GaussianEnergyNormalization.logEnergy 1 (θ i : ℝ) (m i)))
    (fun i => GaussianHermite.rootRatio_weighted_hasSum (m i) ρ (θ i) (hθ i) hρ (hdom i))
  rw [Real.exp_sum]
  exact h

/-- A genuine total-degree polynomial-feature approximation to an arbitrary
positive diagonal Gaussian square-root ratio. The manuscript's spectral and
degree conditions discharge every analytic approximation input. -/
theorem diagonal_gaussian_approximation (m : ι → ℝ) (θ : ι → ℝ≥0)
    (hθ : ∀ i, θ i ≠ 0) {K η : ℝ} (D : ℕ) (hK : 1 ≤ K) (hη : 0 < η)
    (hlower : ∀ i, (θ i : ℝ)⁻¹ ≤ K) (hupper : ∀ i, (θ i : ℝ) ≤ K)
    (hD : (15 / 16 : ℝ) * K * (∑ i, ((θ i : ℝ) - 1) ^ 2) + (∑ i, m i ^ 2) / 2 +
      6 * K * Real.log (1 / η) ≤ (D : ℝ) + 1) :
    ∃ c : TensorHermite.Index ι D → ℝ,
      (∫ x, TensorHermite.standardDensity x *
        (Witness.expansion c (fun a => TensorHermite.tensor (TensorHermite.degrees a) x) -
          Real.sqrt (RelativeGaussian.diagonalPDF m θ x / TensorHermite.standardDensity x)) ^ 2)
            ≤ η ^ 2 := by
  have hK0 : 0 < K := by linarith
  have hθ0 (i : ι) : 0 < (θ i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hθ i))
  have hρ1 := HermiteParameters.rho_gt_one hK
  have hρ : 0 < HermiteParameters.rho K := by linarith
  let E (i : ι) := Real.exp (GaussianEnergyNormalization.logEnergy
    (HermiteParameters.rho K) (θ i : ℝ) (m i) -
      GaussianEnergyNormalization.logEnergy 1 (θ i : ℝ) (m i))
  obtain ⟨c, hc⟩ := product_feature_approximation
    (fun i => GaussianHermite.rootRatio (m i) (θ i))
    (fun i => GaussianHermite.rootRatio_memLp (m i) (θ i) (hθ i)) D hρ1.le E
    (fun i => GaussianHermite.paper_rootRatio_weighted_hasSum (m i) (θ i) (hθ i)
      hK (hlower i) (hupper i))
  refine ⟨c, ?_⟩
  simp_rw [diagonal_rootRatio_product] at hc
  apply hc.trans
  have hE : (∏ i, E i) = Real.exp
      (HermiteParameters.logWeightedEnergy K (fun i => (θ i : ℝ)) m) := by
    dsimp [E]
    rw [← Real.exp_sum, Finset.sum_sub_distrib,
      GaussianEnergyNormalization.sum_normalized_logEnergy _ m hK hθ0 hlower hupper]
  have hden : HermiteParameters.rho K ^ (D + 1) =
      Real.exp (((D : ℝ) + 1) * Real.log (HermiteParameters.rho K)) := by
    rw [add_mul, Real.exp_add, Real.exp_nat_mul, one_mul, Real.exp_log hρ, pow_succ]
  rw [hE, hden, ← Real.exp_sub]
  apply (HermiteParameters.weighted_tail_exponential_bound
    (fun i => (θ i : ℝ)) m D hK hθ0 hlower hupper).trans
  have hF : 0 ≤ ∑ i, ((θ i : ℝ) - 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 ≤ ∑ i, m i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : (15 / 16 : ℝ) * K * (Real.sqrt (∑ i, ((θ i : ℝ) - 1) ^ 2)) ^ 2 +
      (Real.sqrt (∑ i, m i ^ 2)) ^ 2 / 2 + 6 * K * Real.log (1 / η) ≤ (D : ℝ) + 1 := by
    simpa only [Real.sq_sqrt hF, Real.sq_sqrt hU] using hD
  simpa only [Real.sq_sqrt hF, Real.sq_sqrt hU] using
    Parameters.exp_error_le_sq_of_degree hK0 hη hd

end GMM.TensorApproximation

end

/-! ## GaussianDiagonalization -/
noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal

namespace GMM.GaussianDiagonalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The target whitening map in reference-whitened coordinates. -/
def relativeWhitening (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  B.symm.trans A

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem relativeWhitening_apply (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (x : ι → ℝ) :
    relativeWhitening A B x = A (B.symm x) := rfl

/-- The true positive eigenvalues, packaged as admissible scalar variances. -/
def variances (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (i : ι) : ℝ≥0 :=
  ⟨RelativeBounds.eigenvalues A B i, (RelativeBounds.eigenvalues_pos A B i).le⟩

@[simp] theorem coe_variances (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (i : ι) :
    (variances A B i : ℝ) = RelativeBounds.eigenvalues A B i := rfl

theorem variances_ne_zero (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (i : ι) :
    variances A B i ≠ 0 := NNReal.coe_ne_zero.mp (RelativeBounds.eigenvalues_pos A B i).ne'

/-- The actual covariance eigenvector rotation, with orientation U transpose. -/
def rotation (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  GaussianRotation.unitaryEquiv
    (star (RelativeBounds.relativeCovariance_posDef A B).isHermitian.eigenvectorUnitary)

theorem rotation_preservesSquares (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    GaussianRotation.PreservesSquares (rotation A B) :=
  GaussianRotation.unitaryEquiv_preservesSquares _

theorem relativeMatrix_mul_swap (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    RelativeGaussian.relativeMatrix A B * RelativeGaussian.relativeMatrix B A = 1 := by
  unfold RelativeGaussian.relativeMatrix
  rw [← LinearMap.toMatrix'_comp]
  convert (LinearMap.toMatrix'_id (R := ℝ) (n := ι)) using 1
  congr 1
  ext x i
  simp

/-- The relative precision matrix is the transpose Gram matrix of the inverse
relative transport. This is proved directly from the two inverse products. -/
theorem relative_precision_mul_covariance (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    ((RelativeGaussian.relativeMatrix B A).transpose * RelativeGaussian.relativeMatrix B A) *
      RelativeGaussian.relativeCovariance (RelativeGaussian.relativeMatrix A B) = 1 := by
  unfold RelativeGaussian.relativeCovariance
  calc
    _ = (RelativeGaussian.relativeMatrix B A).transpose *
        (RelativeGaussian.relativeMatrix B A * RelativeGaussian.relativeMatrix A B) *
        (RelativeGaussian.relativeMatrix A B).transpose := by noncomm_ring
    _ = (RelativeGaussian.relativeMatrix B A).transpose *
        (RelativeGaussian.relativeMatrix A B).transpose := by
      rw [relativeMatrix_mul_swap, Matrix.mul_one]
    _ = (RelativeGaussian.relativeMatrix A B * RelativeGaussian.relativeMatrix B A).transpose :=
      (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [relativeMatrix_mul_swap, Matrix.transpose_one]

/-- Spectral diagonalization of the actual precision matrix, obtained from
covariance diagonalization and inverse uniqueness. -/
theorem relative_precision_spectral (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    (RelativeGaussian.relativeMatrix B A).transpose * RelativeGaussian.relativeMatrix B A =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ)
        (RelativeBounds.relativeCovariance_posDef A B).isHermitian.eigenvectorUnitary
        (Matrix.diagonal (fun i => (RelativeBounds.eigenvalues A B i)⁻¹)) := by
  let R := RelativeGaussian.relativeCovariance (RelativeGaussian.relativeMatrix A B)
  let Q := (RelativeGaussian.relativeMatrix B A).transpose * RelativeGaussian.relativeMatrix B A
  let hR := (RelativeBounds.relativeCovariance_posDef A B).isHermitian
  let F := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hR.eigenvectorUnitary
  let D := Matrix.diagonal (RelativeBounds.eigenvalues A B)
  let E := Matrix.diagonal (fun i => (RelativeBounds.eigenvalues A B i)⁻¹)
  have hdiag : R = F D := by
    simpa only [R, F, D, hR, RelativeBounds.eigenvalues, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using hR.spectral_theorem
  have hDE : D * E = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [(RelativeBounds.eigenvalues_pos A B i).ne']
    · simp [h]
  have hright : R * F E = 1 := by
    rw [hdiag, ← map_mul, hDE, map_one]
  have hleft : Q * R = 1 := relative_precision_mul_covariance A B
  change Q = F E
  calc
    Q = Q * (R * F E) := by rw [hright, Matrix.mul_one]
    _ = (Q * R) * F E := (Matrix.mul_assoc _ _ _).symm
    _ = F E := by rw [hleft, Matrix.one_mul]

omit [DecidableEq ι] in
theorem sum_sq_mulVec_eq (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (∑ i, (M.mulVec x i) ^ 2) = x ⬝ᵥ ((M.transpose * M).mulVec x) := by
  calc
    _ = (M.mulVec x) ⬝ᵥ (M.mulVec x) := by simp only [dotProduct, pow_two]
    _ = _ := by
      conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The actual whitened quadratic form becomes the coordinatewise inverse-
variance form under the covariance eigenvector rotation. -/
theorem relative_quadratic_diagonal (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (x : ι → ℝ) :
    (∑ i, (relativeWhitening A B x i) ^ 2) =
      ∑ i, (rotation A B x i) ^ 2 / (variances A B i : ℝ) := by
  have hx : relativeWhitening A B x = (RelativeGaussian.relativeMatrix B A).mulVec x := by
    simp [RelativeGaussian.relativeMatrix]
  rw [hx, sum_sq_mulVec_eq, relative_precision_spectral]
  let U := (RelativeBounds.relativeCovariance_posDef A B).isHermitian.eigenvectorUnitary
  have hstar : (U : Matrix ι ι ℝ).transpose = star (U : Matrix ι ι ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  change x ⬝ᵥ ((Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
    (Matrix.diagonal (fun i => (RelativeBounds.eigenvalues A B i)⁻¹))).mulVec x) = _
  rw [Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hstar]
  change (rotation A B x) ⬝ᵥ
    (Matrix.diagonal (fun i => (RelativeBounds.eigenvalues A B i)⁻¹)).mulVec (rotation A B x) = _
  simp only [dotProduct, Matrix.mulVec_diagonal, coe_variances, div_eq_mul_inv, pow_two]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
theorem log_diagonalPDF (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (x : ι → ℝ) :
    Real.log (RelativeGaussian.diagonalPDF m v x) =
      -(∑ _ : ι, Real.log (2 * Real.pi) / 2) -
      (1 / 2 : ℝ) * (∑ i, Real.log (v i : ℝ)) -
      (1 / 2 : ℝ) * (∑ i, (x i - m i) ^ 2 / (v i : ℝ)) := by
  unfold RelativeGaussian.diagonalPDF
  rw [Real.log_prod (fun i _ => (gaussianPDFReal_pos (m i) (v i) (x i) (hv i)).ne')]
  simp_rw [RelativeGaussian.log_gaussianPDFReal _ _ (hv _)]
  calc
    _ = ∑ i, (-(Real.log (2 * Real.pi) / 2) - Real.log (v i : ℝ) / 2 -
        (1 / 2 : ℝ) * ((x i - m i) ^ 2 / (v i : ℝ))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
        ← Finset.mul_sum]
      ring

/-- Positive normalized densities with the same log shape must have the same
normalizing constant. This eliminates determinant-factor bookkeeping. -/
theorem normalized_eq_of_log_constant {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp_mass : (∫ x, p x ∂μ) = 1) (hq_mass : (∫ x, q x ∂μ) = 1)
    (C : ℝ) (hlog : ∀ x, Real.log (p x) = C + Real.log (q x)) : p = q := by
  have hpoint (x : X) : p x = Real.exp C * q x := by
    apply Real.log_injOn_pos (hp x) (mul_pos (Real.exp_pos _) (hq x))
    rw [Real.log_mul (Real.exp_ne_zero _) (hq x).ne', Real.log_exp]
    exact hlog x
  have hmass : 1 = Real.exp C := by
    calc
      1 = ∫ x, p x ∂μ := hp_mass.symm
      _ = ∫ x, Real.exp C * q x ∂μ := integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = Real.exp C := by rw [integral_const_mul, hq_mass, mul_one]
  funext x
  rw [hpoint, ← hmass, one_mul]

/-- An arbitrary full covariance Gaussian, in reference-whitened coordinates,
is exactly a rotated product Gaussian with the genuine covariance eigenvalues.
Both sides are actual normalized densities; no diagonal-density premise remains. -/
theorem relativeDensity_eq_diagonal (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (m n y : ι → ℝ) :
    AffineHermite.gaussianDensity (relativeWhitening A B) (RelativeGaussian.relativeOffset B m n) y =
      RelativeGaussian.diagonalPDF
        (rotation A B (RelativeGaussian.relativeOffset B m n)) (variances A B) (rotation A B y) := by
  let L := relativeWhitening A B
  let b := RelativeGaussian.relativeOffset B m n
  let O := rotation A B
  let v := variances A B
  let C := Real.log (AffineHermite.jacobian L) + (1 / 2 : ℝ) * ∑ i, Real.log (v i : ℝ)
  have hv (i : ι) : v i ≠ 0 := variances_ne_zero A B i
  have hqmass : (∫ x, RelativeGaussian.diagonalPDF (O b) v (O x)) = 1 := by
    rw [GaussianRotation.integral_comp_rotation O (rotation_preservesSquares A B)]
    exact RelativeGaussian.diagonalPDF_integral_one (O b) v hv
  have hquad (x : ι → ℝ) : (∑ i, (L (x - b) i) ^ 2) =
      ∑ i, (O x i - O b i) ^ 2 / (v i : ℝ) := by
    simpa only [map_sub, Pi.sub_apply] using relative_quadratic_diagonal A B (x - b)
  have hlog (x : ι → ℝ) : Real.log (AffineHermite.gaussianDensity L b x) =
      C + Real.log (RelativeGaussian.diagonalPDF (O b) v (O x)) := by
    rw [RelativeGaussian.log_affineGaussianDensity, log_diagonalPDF _ _ hv, hquad]
    dsimp [C]
    ring
  have h := normalized_eq_of_log_constant (volume : Measure (ι → ℝ))
    (AffineHermite.gaussianDensity L b) (fun x => RelativeGaussian.diagonalPDF (O b) v (O x))
    (AffineHermite.gaussianDensity_pos L b)
    (fun x => RelativeGaussian.diagonalPDF_pos (O b) v hv (O x))
    (AffineHermite.gaussianDensity L b).mass_one hqmass C hlog
  exact congrFun h y

/-- The diagonalized covariance error is exactly the original Frobenius error. -/
theorem variances_error_eq (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    (∑ i, ((variances A B i : ℝ) - 1) ^ 2) = RelativeBounds.covarianceErrorSq A B := by
  simpa only [coe_variances] using (RelativeBounds.covarianceErrorSq_spectral A B).symm

/-- The covariance eigenvector rotation preserves the whitened mean displacement. -/
theorem rotated_offset_sq (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    (∑ i, (rotation A B (RelativeGaussian.relativeOffset B m n) i) ^ 2) =
      RelativeBounds.displacementSq B m n :=
  rotation_preservesSquares A B (RelativeGaussian.relativeOffset B m n)

end GMM.GaussianDiagonalization

end

/-! ## GaussianApproximation -/
/-!
# Full-covariance Gaussian square-root approximation

The weighted root error is transported exactly to reference-whitened
coordinates. The diagonal Gaussian theorem, spectral rotation, and proved
invariance of the finite total-degree Hermite span are then combined.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators

namespace GMM.GaussianApproximation

open AffineHermite RelativeGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The determinant scaling of the target whitening map expressed in reference
coordinates. -/
theorem jacobian_relativeWhitening (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    jacobian (B.symm.trans A) = jacobian A / jacobian B := by
  unfold jacobian
  change |LinearMap.det (A.toLinearMap.comp B.symm.toLinearMap)| = _
  rw [LinearMap.det_comp, LinearEquiv.det_coe_symm, abs_mul, abs_inv]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Exact centering and whitening composition. -/
theorem relativeWhitening_referenceCoordinates
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n x : ι → ℝ) :
    (B.symm.trans A) (B (x - n) - relativeOffset B m n) = A (x - m) := by
  have he : B (x - n) - relativeOffset B m n = B (x - m) := by
    rw [relativeOffset, ← map_sub]
    congr 1
    abel
  rw [he]
  simp

omit [DecidableEq ι] in
/-- The actual target density factors by the reference Jacobian and the
relative Gaussian density. -/
theorem target_density_referenceCoordinates
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n x : ι → ℝ) :
    gaussianDensity A m x = jacobian B *
      gaussianDensity (B.symm.trans A) (relativeOffset B m n) (B (x - n)) := by
  rw [gaussianDensity_formula, gaussianDensity_formula,
    relativeWhitening_referenceCoordinates, jacobian_relativeWhitening]
  have hB := (jacobian_pos B).ne'
  field_simp

omit [DecidableEq ι] in
/-- The reference becomes the standard product Gaussian in its own whitened
coordinates. -/
theorem reference_density_referenceCoordinates
    (B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n x : ι → ℝ) :
    gaussianDensity B n x = jacobian B * TensorHermite.standardDensity (B (x - n)) :=
  gaussianDensity_formula B n x

omit [DecidableEq ι] in
/-- Jacobians cancel in the genuine target/reference density ratio. -/
theorem ratio_referenceCoordinates
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n x : ι → ℝ) :
    gaussianDensity A m x / gaussianDensity B n x =
      gaussianDensity (B.symm.trans A) (relativeOffset B m n) (B (x - n)) /
        TensorHermite.standardDensity (B (x - n)) := by
  rw [target_density_referenceCoordinates A B m n x,
    reference_density_referenceCoordinates]
  exact mul_div_mul_left _ _ (jacobian_pos B).ne'

omit [DecidableEq ι] in
/-- Exact transport of the weighted square-root approximation error through
the reference's affine whitening map. -/
theorem root_error_referenceCoordinates
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (P : (ι → ℝ) → ℝ) :
    (∫ x, gaussianDensity B n x *
      (P (B (x - n)) - Real.sqrt (gaussianDensity A m x / gaussianDensity B n x)) ^ 2) =
      ∫ y, TensorHermite.standardDensity y *
        (P y - Real.sqrt (gaussianDensity (B.symm.trans A) (relativeOffset B m n) y /
          TensorHermite.standardDensity y)) ^ 2 := by
  have he : (fun x => gaussianDensity B n x *
      (P (B (x - n)) - Real.sqrt (gaussianDensity A m x / gaussianDensity B n x)) ^ 2) =
      (fun x => jacobian B * (TensorHermite.standardDensity (whitening B n x) *
        (P (whitening B n x) - Real.sqrt
          (gaussianDensity (B.symm.trans A) (relativeOffset B m n) (whitening B n x) /
            TensorHermite.standardDensity (whitening B n x))) ^ 2)) := by
    funext x
    rw [whitening_apply, ratio_referenceCoordinates,
      reference_density_referenceCoordinates]
    ring
  rw [he]
  exact integral_scaled_pullback (whitening B n) (jacobian B) (jacobian_pos B)
    (map_whitening B n) (fun y => TensorHermite.standardDensity y *
      (P y - Real.sqrt (gaussianDensity (B.symm.trans A) (relativeOffset B m n) y /
        TensorHermite.standardDensity y)) ^ 2)

omit [DecidableEq ι] in
/-- Every finite affine-Hermite root-error integrand is genuinely integrable.
Thus the approximation inequality cannot rely on the default value of a
nonintegrable Bochner integral. No error or conditioning hypothesis is needed. -/
theorem root_error_integrable
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    (D : ℕ) (c : TensorHermite.Index ι D → ℝ) :
    Integrable (fun x => gaussianDensity B n x *
      ((∑ a, c a * TensorHermite.tensor (TensorHermite.degrees a) (B (x - n))) -
        Real.sqrt (gaussianDensity A m x / gaussianDensity B n x)) ^ 2) volume := by
  let R := AffineHermite.references Unit D (fun _ => B) (fun _ => n)
  have hp := Witness.weightedExpansion_memLp R () c
  have hg := Witness.sqrtDensity_memLp (gaussianDensity A m)
  have hi : Integrable (fun x =>
      (Witness.weightedExpansion R () c x - Real.sqrt (gaussianDensity A m x)) ^ 2) volume :=
    (hp.sub hg).integrable_sq
  apply hi.congr
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Witness.weightedExpansion, Witness.expansion, R,
      AffineHermite.references, AffineHermite.whitening_apply] using
      (Witness.weighted_ratio_error_eq
        (P := ∑ a, c a * TensorHermite.tensor (TensorHermite.degrees a) (B (x - n)))
        (gaussianDensity_pos B n x) ((gaussianDensity A m).nonneg x))

/-- The actual full-covariance Gaussian approximation theorem.

Under relative spectral conditioning and the manuscript's explicit total-degree
threshold, there is a coefficient vector in precisely the existing affine
Hermite feature system whose reference-weighted squared root error is at most
`η²`. The diagonal approximation, covariance rotation, polynomial span, and
reference whitening transport are all proved, not caller-supplied certificates.
-/
theorem exists_coefficients
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    (K : ℝ) (hK : 1 ≤ K)
    (hlower : ∀ i, (RelativeBounds.eigenvalues A B i)⁻¹ ≤ K)
    (hupper : ∀ i, RelativeBounds.eigenvalues A B i ≤ K)
    (η : ℝ) (hη : 0 < η) (D : ℕ)
    (hD : (15 / 16 : ℝ) * K * RelativeBounds.covarianceErrorSq A B +
      RelativeBounds.displacementSq B m n / 2 + 6 * K * Real.log (1 / η) ≤ (D : ℝ) + 1) :
    ∃ c : TensorHermite.Index ι D → ℝ,
      (∫ x, gaussianDensity B n x *
        ((∑ a, c a * TensorHermite.tensor (TensorHermite.degrees a) (B (x - n))) -
          Real.sqrt (gaussianDensity A m x / gaussianDensity B n x)) ^ 2) ≤ η ^ 2 := by
  let O := GaussianDiagonalization.rotation A B
  let θ := GaussianDiagonalization.variances A B
  let b := relativeOffset B m n
  have hθ (i : ι) : θ i ≠ 0 := GaussianDiagonalization.variances_ne_zero A B i
  have hlow (i : ι) : (θ i : ℝ)⁻¹ ≤ K := by
    simpa only [θ, GaussianDiagonalization.coe_variances] using hlower i
  have hupp (i : ι) : (θ i : ℝ) ≤ K := by
    simpa only [θ, GaussianDiagonalization.coe_variances] using hupper i
  have hD' : (15 / 16 : ℝ) * K * (∑ i, ((θ i : ℝ) - 1) ^ 2) +
      (∑ i, (O b i) ^ 2) / 2 + 6 * K * Real.log (1 / η) ≤ (D : ℝ) + 1 := by
    simpa only [O, θ, b, GaussianDiagonalization.variances_error_eq,
      GaussianDiagonalization.rotated_offset_sq] using hD
  obtain ⟨c, hc⟩ := TensorApproximation.diagonal_gaussian_approximation
    (O b) θ hθ D hK hη hlow hupp hD'
  obtain ⟨d, hd⟩ := HermitePolynomialSpan.linear_transform_expansion
    (LinearMap.toMatrix' O.toLinearMap) D c
  have hd' (y : ι → ℝ) :
      (∑ a, c a * TensorHermite.tensor (TensorHermite.degrees a) (O y)) =
        ∑ a, d a * TensorHermite.tensor (TensorHermite.degrees a) y := by
    simpa only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe] using hd y
  have hpdf (y : ι → ℝ) : gaussianDensity (B.symm.trans A) b y = diagonalPDF (O b) θ (O y) :=
    GaussianDiagonalization.relativeDensity_eq_diagonal A B m n y
  refine ⟨d, ?_⟩
  rw [root_error_referenceCoordinates A B m n
    (fun y => ∑ a, d a * TensorHermite.tensor (TensorHermite.degrees a) y)]
  calc
    _ = ∫ y, TensorHermite.standardDensity y *
        ((∑ a, c a * TensorHermite.tensor (TensorHermite.degrees a) (O y)) -
          Real.sqrt (diagonalPDF (O b) θ (O y) / TensorHermite.standardDensity y)) ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [hd' y, hpdf y]
    _ = ∫ y, TensorHermite.standardDensity y *
        ((∑ a, c a * TensorHermite.tensor (TensorHermite.degrees a) y) -
          Real.sqrt (diagonalPDF (O b) θ y / TensorHermite.standardDensity y)) ^ 2 :=
      GaussianRotation.root_error_rotation O (GaussianDiagonalization.rotation_preservesSquares A B)
        (fun y => ∑ a, c a * TensorHermite.tensor (TensorHermite.degrees a) y)
        (diagonalPDF (O b) θ)
    _ ≤ η ^ 2 := by simpa only [Witness.expansion] using hc

end GMM.GaussianApproximation

end

/-! ## GaussianCertificates -/
/-!
# Certificates from the manuscript's Gaussian coverage bounds

The whitened displacement bound is Δ(1+Δ), exactly as in the coverage
hypothesis. It is not strengthened to Δ². Actual Gaussian log moments give
the concrete positive-log scale 3Δ³, and the same coverage parameters bound
the degree threshold for square-root approximation.
-/

noncomputable section

open MeasureTheory

namespace GMM.GaussianCertificates

def momentScale (Δ : ℝ) : ℝ := 3 * Δ ^ 3

theorem momentScale_ge_one {Δ : ℝ} (hΔ : 1 ≤ Δ) : 1 ≤ momentScale Δ := by
  have hp := pow_le_pow_right₀ hΔ (by decide : 1 ≤ 3)
  norm_num only [pow_one] at hp
  unfold momentScale
  linarith

theorem rootTolerance_pos {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 1 ≤ Δ) :
    0 < Budget.rootTolerance ε (momentScale Δ) := by
  have hL := momentScale_ge_one hΔ
  unfold Budget.rootTolerance
  positivity

theorem positiveLog_sq_le_log_sq (t : ℝ) : LogMixture.positiveLog t ^ 2 ≤ Real.log t ^ 2 := by
  unfold LogMixture.positiveLog
  by_cases h : 0 ≤ Real.log t
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h)]
    simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (Real.log t)

/-- The coverage displacement Δ(1+Δ) suffices for the advertised 3Δ³ scale. -/
theorem scalar_moment_bound {Δ F2 U2 : ℝ} (hΔ : 1 ≤ Δ)
    (hF0 : 0 ≤ F2) (hU0 : 0 ≤ U2)
    (hF : F2 ≤ Δ ^ 2) (hU : U2 ≤ Δ * (1 + Δ)) :
    (Δ * F2 + U2) ^ 2 / 4 + F2 / 2 + Δ * U2 ≤ momentScale Δ ^ 2 := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have h23 : Δ ^ 2 ≤ Δ ^ 3 := pow_le_pow_right₀ hΔ (by decide)
  have h26 : Δ ^ 2 ≤ Δ ^ 6 := pow_le_pow_right₀ hΔ (by decide)
  have h36 : Δ ^ 3 ≤ Δ ^ 6 := pow_le_pow_right₀ hΔ (by decide)
  have hU2 : U2 ≤ 2 * Δ ^ 2 := by nlinarith
  have hΔF : Δ * F2 ≤ Δ ^ 3 := by
    have hh := mul_le_mul_of_nonneg_left hF hΔ0
    nlinarith
  have hΔU : Δ * U2 ≤ 2 * Δ ^ 3 := by
    have hh := mul_le_mul_of_nonneg_left hU2 hΔ0
    nlinarith
  have hsum : Δ * F2 + U2 ≤ 3 * Δ ^ 3 := by linarith
  have hsq := (sq_le_sq₀ (add_nonneg (mul_nonneg hΔ0 hF0) hU0)
    (by positivity : 0 ≤ 3 * Δ ^ 3)).mpr hsum
  unfold momentScale
  nlinarith [sq_nonneg (Δ ^ 3)]

section Gaussians

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive part of an actual full Gaussian log-density ratio has a
finite weighted second moment, with no spectral-bound premise. -/
theorem positiveLog_moment_integrable
    (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    Integrable (fun x => AffineHermite.gaussianDensity A m x *
      LogMixture.positiveLog (AffineHermite.gaussianDensity A m x /
        AffineHermite.gaussianDensity B n x) ^ 2) volume := by
  have hfull := RelativeGaussian.affineLogRatio_sq_integrable A B m n
  have hg := (AffineHermite.gaussianDensity A m).integrable.aemeasurable
  have hh := (AffineHermite.gaussianDensity B n).integrable.aemeasurable
  have hm : AEStronglyMeasurable (fun x => AffineHermite.gaussianDensity A m x *
      LogMixture.positiveLog (AffineHermite.gaussianDensity A m x /
        AffineHermite.gaussianDensity B n x) ^ 2) volume := by
    exact (hg.mul ((aemeasurable_const.max (hg.div hh).log).pow_const 2)).aestronglyMeasurable
  apply hfull.mono_nonneg hm
  · exact Filter.Eventually.of_forall fun x =>
      mul_nonneg ((AffineHermite.gaussianDensity A m).nonneg x) (sq_nonneg _)
  · apply Filter.Eventually.of_forall
    intro x
    exact mul_le_mul_of_nonneg_left (positiveLog_sq_le_log_sq _)
      ((AffineHermite.gaussianDensity A m).nonneg x)

/-- Actual Gaussian log moment under the manuscript's full covariance and
whitened mean coverage assumptions. -/
theorem log_moment_le (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (Δ : ℝ)
    (hΔ : 1 ≤ Δ)
    (hF : RelativeBounds.covarianceErrorSq A B ≤ Δ ^ 2)
    (hU : RelativeBounds.displacementSq B m n ≤ Δ * (1 + Δ))
    (hlower : ∀ i, (RelativeBounds.eigenvalues A B i)⁻¹ ≤ Δ)
    (hupper : ∀ i, RelativeBounds.eigenvalues A B i ≤ Δ) :
    (∫ x, AffineHermite.gaussianDensity A m x * RelativeGaussian.affineLogRatio A B m n x ^ 2) ≤
      momentScale Δ ^ 2 := by
  have h := RelativeBounds.affineLogRatio_second_moment_le A B m n Δ hlower hupper
  exact h.trans (scalar_moment_bound hΔ (RelativeBounds.covarianceErrorSq_nonneg A B)
    (RelativeBounds.displacementSq_nonneg B m n) hF hU)

/-- The precise component moment certificate consumed by the mixture and KL
floor proofs. Integrability is proved separately for reuse. -/
theorem positiveLog_moment_le (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (Δ : ℝ)
    (hΔ : 1 ≤ Δ)
    (hF : RelativeBounds.covarianceErrorSq A B ≤ Δ ^ 2)
    (hU : RelativeBounds.displacementSq B m n ≤ Δ * (1 + Δ))
    (hlower : ∀ i, (RelativeBounds.eigenvalues A B i)⁻¹ ≤ Δ)
    (hupper : ∀ i, RelativeBounds.eigenvalues A B i ≤ Δ) :
    (∫ x, AffineHermite.gaussianDensity A m x *
      LogMixture.positiveLog (AffineHermite.gaussianDensity A m x /
        AffineHermite.gaussianDensity B n x) ^ 2) ≤ momentScale Δ ^ 2 := by
  apply (integral_mono (positiveLog_moment_integrable A B m n)
    (RelativeGaussian.affineLogRatio_sq_integrable A B m n) (fun x =>
      mul_le_mul_of_nonneg_left (positiveLog_sq_le_log_sq _)
        ((AffineHermite.gaussianDensity A m).nonneg x))).trans
    (log_moment_le A B m n Δ hΔ hF hU hlower hupper)

end Gaussians

/-- A common degree threshold for every covered Gaussian component. -/
def degreeRequirement (ε Δ : ℝ) : ℝ :=
  (15 / 16 : ℝ) * Δ ^ 3 + Δ * (1 + Δ) / 2 +
    6 * Δ * Real.log (1 / Budget.rootTolerance ε (momentScale Δ))

theorem component_degree_le_requirement {ε Δ F2 U2 : ℝ} (hΔ : 1 ≤ Δ)
    (hF : F2 ≤ Δ ^ 2) (hU : U2 ≤ Δ * (1 + Δ)) :
    (15 / 16 : ℝ) * Δ * F2 + U2 / 2 +
      6 * Δ * Real.log (1 / Budget.rootTolerance ε (momentScale Δ)) ≤
      degreeRequirement ε Δ := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have hh := mul_le_mul_of_nonneg_left hF
    (show 0 ≤ (15 / 16 : ℝ) * Δ by positivity)
  unfold degreeRequirement
  nlinarith

theorem component_degree_threshold {ε Δ F2 U2 : ℝ} {D : ℕ} (hΔ : 1 ≤ Δ)
    (hF : F2 ≤ Δ ^ 2) (hU : U2 ≤ Δ * (1 + Δ))
    (hD : degreeRequirement ε Δ ≤ (D : ℝ) + 1) :
    (15 / 16 : ℝ) * Δ * F2 + U2 / 2 +
      6 * Δ * Real.log (1 / Budget.rootTolerance ε (momentScale Δ)) ≤ (D : ℝ) + 1 :=
  (component_degree_le_requirement hΔ hF hU).trans hD

end GMM.GaussianCertificates

end

/-! ## GaussianLearner -/
/-!
# Full-covariance Gaussian mixture fitting from a fixed covering reference list

This module closes the analytic, statistical, and optimization proof chain.
The main theorem has only concrete Gaussian coverage inequalities, IID fitting
samples, and explicit degree/sample/iteration budgets as mathematical inputs.
It does not assume polynomial approximation, moment bounds, a uniform
convergence event, or an empirical optimizer's achieved accuracy.

The reference list is fixed before the fitting samples. Producing such a list
by an external warm-start algorithm is a separate theorem. The exact-real
learner uses the proved finite projected-subgradient iteration; this theorem
does not assert a floating-point implementation or a bit-operation bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GMM.GaussianLearner

variable {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
  [DecidableEq J] [DecidableEq ι] [Nonempty J]

/-- Concrete component/reference coverage in the manuscript's coordinates.
`A` whitens the target and `B` whitens its reference. The eigenvalues belong
to the actual relative covariance `B A⁻¹ (B A⁻¹)ᵀ`. -/
structure Coverage (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) (Δ : ℝ) : Prop where
  lower : ∀ i, (RelativeBounds.eigenvalues A B i)⁻¹ ≤ Δ
  upper : ∀ i, RelativeBounds.eigenvalues A B i ≤ Δ
  covariance : RelativeBounds.covarianceErrorSq A B ≤ Δ ^ 2
  displacement : RelativeBounds.displacementSq B m n ≤ Δ * (1 + Δ)

/-- The true finite Gaussian mixture, with nondegenerate full covariances. -/
def targetDensity (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ) :
    Density (volume : Measure (ι → ℝ)) :=
  Witness.mixture w hw hsum (fun i => AffineHermite.gaussianDensity (A i) (m i))

omit [DecidableEq ι] in
theorem targetDensity_pos (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ) (x : ι → ℝ) :
    0 < targetDensity w hw hsum A m x :=
  LogMixture.weighted_positive_sum w
    (fun i => AffineHermite.gaussianDensity (A i) (m i) x) hw hsum
    (fun i => AffineHermite.gaussianDensity_pos (A i) (m i) x)

/-- The actual estimator uses the reference list, fitting data, degree,
accuracy parameter, and iteration count. It does not use the unknown target
parameters, mixture weights, or the component-to-reference matching. -/
def learnedDensity (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (D : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : ℕ} (sample : Fin s → ι → ℝ) (T : ℕ) : Density (volume : Measure (ι → ℝ)) :=
  Learner.learnedDensity (AffineHermite.references J D B n) ε hε hε1 sample T

/-- Rounding the proved analytic degree threshold gives a usable natural degree. -/
def degree (ε Δ : ℝ) : ℕ := Nat.ceil (GaussianCertificates.degreeRequirement ε Δ)

theorem degree_sufficient (ε Δ : ℝ) :
    GaussianCertificates.degreeRequirement ε Δ ≤ (degree ε Δ : ℝ) + 1 := by
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

/-- A positive natural sample count meeting the explicit uniform-convergence budget. -/
def sampleCount (D : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (Learner.sampleRequirement (J := J) (N := TensorHermite.Index ι D) ε δ))

/-- A positive natural iteration count meeting the proved projected-gradient budget. -/
def iterationCount (D : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (Learner.iterationRequirement (J := J) (N := TensorHermite.Index ι D) ε))

omit [DecidableEq J] [DecidableEq ι] [Nonempty J] in
theorem sampleCount_pos (D : ℕ) (ε δ : ℝ) : 0 < sampleCount (J := J) (ι := ι) D ε δ := by
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

omit [DecidableEq J] [DecidableEq ι] [Nonempty J] in
theorem sampleCount_sufficient (D : ℕ) (ε δ : ℝ) :
    Learner.sampleRequirement (J := J) (N := TensorHermite.Index ι D) ε δ ≤
      (sampleCount (J := J) (ι := ι) D ε δ : ℝ) := by
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

omit [DecidableEq J] [DecidableEq ι] [Nonempty J] in
theorem iterationCount_pos (D : ℕ) (ε : ℝ) : 0 < iterationCount (J := J) (ι := ι) D ε := by
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

omit [DecidableEq J] [DecidableEq ι] [Nonempty J] in
theorem iterationCount_sufficient (D : ℕ) (ε : ℝ) :
    Learner.iterationRequirement (J := J) (N := TensorHermite.Index ι D) ε ≤
      (iterationCount (J := J) (ι := ι) D ε : ℝ) := by
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- Every covered full-covariance target mixture has an actual feasible PSD
model with finite KL at most `ε²/8`. All approximation and log-moment
certificates are derived here from the Gaussian coverage inequalities. -/
theorem exists_kl_witness
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (Δ : ℝ) (hΔ : 1 ≤ Δ)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) Δ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (D : ℕ)
    (hD : GaussianCertificates.degreeRequirement ε Δ ≤ (D : ℝ) + 1) :
    ∃ C : Feasible J (TensorHermite.Index ι D),
      Integrable (fun x => targetDensity w hw hsum A m x * Real.log
        (targetDensity w hw hsum A m x /
          Assembly.paperModel (AffineHermite.references J D B n) ε hε hε1 C x)) ∧
      Distances.kl (targetDensity w hw hsum A m)
        (Assembly.paperModel (AffineHermite.references J D B n) ε hε hε1 C) ≤ ε ^ 2 / 8 := by
  let R := AffineHermite.references J D B n
  let g : I → Density (volume : Measure (ι → ℝ)) :=
    fun i => AffineHermite.gaussianDensity (A i) (m i)
  let L := GaussianCertificates.momentScale Δ
  let η := Budget.rootTolerance ε L
  have hL : 1 ≤ L := GaussianCertificates.momentScale_ge_one hΔ
  have hη : 0 < η := GaussianCertificates.rootTolerance_pos hε hΔ
  have hcoeff (i : I) : ∃ c : TensorHermite.Index ι D → ℝ,
      (∫ x, R.reference (matchRef i) x *
        (Witness.expansion c (R.feature (matchRef i) x) -
          Real.sqrt (g i x / R.reference (matchRef i) x)) ^ 2) ≤ η ^ 2 := by
    have hdegree : (15 / 16 : ℝ) * Δ *
        RelativeBounds.covarianceErrorSq (A i) (B (matchRef i)) +
        RelativeBounds.displacementSq (B (matchRef i)) (m i) (n (matchRef i)) / 2 +
        6 * Δ * Real.log (1 / η) ≤ (D : ℝ) + 1 :=
      GaussianCertificates.component_degree_threshold hΔ
        (hcover i).covariance (hcover i).displacement hD
    obtain ⟨c, hc⟩ := GaussianApproximation.exists_coefficients
      (A i) (B (matchRef i)) (m i) (n (matchRef i)) Δ hΔ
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
    GaussianCertificates.positiveLog_moment_le (A i) (B (matchRef i))
      (m i) (n (matchRef i)) Δ hΔ (hcover i).covariance (hcover i).displacement
      (hcover i).lower (hcover i).upper
  obtain ⟨C, _, hInt, hKL⟩ := Assembly.exists_psd_kl_witness R w hw hsum g hg
    matchRef c href hε hε1 hL hc hlog hmoment
  exact ⟨C, hInt, hKL⟩

/-- The KL integral is finite for every data vector and every iteration count.
This rules out interpreting a nonintegrable real integral as zero, even for
data outside the high-probability success event. -/
theorem learnedDensity_kl_integrable
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (Δ : ℝ) (hΔ : 1 ≤ Δ)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) Δ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (D : ℕ)
    (hD : GaussianCertificates.degreeRequirement ε Δ ≤ (D : ℝ) + 1)
    {s : ℕ} (sample : Fin s → ι → ℝ) (T : ℕ) :
    Integrable (fun x => targetDensity w hw hsum A m x * Real.log
      (targetDensity w hw hsum A m x / learnedDensity B n D ε hε hε1 sample T x)) := by
  obtain ⟨C, hInt, _⟩ := exists_kl_witness w hw hsum A m B n matchRef Δ hΔ
    hcover ε hε hε1 D hD
  exact Learner.learnedDensity_kl_integrable_of_witness (AffineHermite.references J D B n)
    (targetDensity w hw hsum A m) ε hε hε1
    (fun j x => AffineHermite.gaussianDensity_pos (B j) (n j) x)
    (targetDensity_pos w hw hsum A m) C hInt sample T

/-- The complete fixed-reference Gaussian-mixture fitting theorem.

The returned model is the actual finite projected-subgradient estimator.
The union of the KL and total-variation failure events has outer probability
at most `δ`. All theorem inputs are concrete Gaussian coverage, IID laws,
or explicit numerical budgets; the analytic and learning reductions are
proved within the project.
-/
theorem fit_kl_tv_failure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (Δ : ℝ) (hΔ : 1 ≤ Δ)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) Δ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (D : ℕ)
    (hD : GaussianCertificates.degreeRequirement ε Δ ≤ (D : ℝ) + 1)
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
  obtain ⟨C, hInt, hKL⟩ := exists_kl_witness w hw hsum A m B n matchRef Δ hΔ
    hcover ε hε hε1 D hD
  exact Learner.kl_tv_failure_le_of_witness (AffineHermite.references J D B n)
    (targetDensity w hw hsum A m) ε hε hε1
    (fun j x => AffineHermite.gaussianDensity_pos (B j) (n j) x)
    (targetDensity_pos w hw hsum A m) C hInt hKL hs sample hindep hmeas hlaw
    hδ hsample T hT hiterations

/-- The manuscript's TV guarantee, as a direct corollary of the joint bound. -/
theorem fit_tv_failure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (Δ : ℝ) (hΔ : 1 ≤ Δ)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) Δ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (D : ℕ)
    (hD : GaussianCertificates.degreeRequirement ε Δ ≤ (D : ℝ) + 1)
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
  exact fit_kl_tv_failure w hw hsum A m B n matchRef Δ hΔ hcover ε hε hε1 D hD
    hs sample hindep hmeas hlaw δ hδ hsample T hT hiterations

/-- Fully specified degree and iteration count: only an IID sample family of
the rounded sufficient size is needed. -/
theorem fit_tv_failure_default {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ)
    (matchRef : I → J) (Δ : ℝ) (hΔ : 1 ≤ Δ)
    (hcover : ∀ i, Coverage (A i) (B (matchRef i)) (m i) (n (matchRef i)) Δ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (sample : Fin (sampleCount (J := J) (ι := ι) (degree ε Δ) ε δ) → Ω → ι → ℝ)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) = (targetDensity w hw hsum A m).toMeasure) :
    P.real {ω | ε < Distances.tv (targetDensity w hw hsum A m)
      (learnedDensity B n (degree ε Δ) ε hε hε1 (fun i => sample i ω)
        (iterationCount (J := J) (ι := ι) (degree ε Δ) ε))} ≤ δ := by
  exact fit_tv_failure w hw hsum A m B n matchRef Δ hΔ hcover ε hε hε1 (degree ε Δ)
    (degree_sufficient ε Δ) (sampleCount_pos _ _ _) sample hindep hmeas hlaw δ hδ
    (sampleCount_sufficient _ _ _) (iterationCount (J := J) (ι := ι) (degree ε Δ) ε)
    (iterationCount_pos _ _) (iterationCount_sufficient _ _)

end GMM.GaussianLearner

end

/-! ## GaussianExamples -/
/-!
# Concrete Gaussian coverage and learner examples

Each nondegenerate Gaussian covers itself with `Δ = 1`. Consequently a fixed
reference list containing the exact target components satisfies every coverage
premise of the default learner. This is a usage example, rather than an
algorithm for obtaining reference parameters from unknown target parameters.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GMM.GaussianExamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem relativeMatrix_self (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    RelativeGaussian.relativeMatrix A A = 1 := by
  unfold RelativeGaussian.relativeMatrix
  have h : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by
    ext x i
    simp
  rw [h, LinearMap.toMatrix'_id]

theorem relativeCovariance_self (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    RelativeGaussian.relativeCovariance (RelativeGaussian.relativeMatrix A A) = 1 := by
  simp [relativeMatrix_self, RelativeGaussian.relativeCovariance]

private theorem eigenvalues_eq_one_of_eq_one (M : Matrix ι ι ℝ)
    (hM : M.IsHermitian) (h : M = 1) (i : ι) : hM.eigenvalues i = 1 := by
  subst M
  rw [hM.eigenvalues_eq, Matrix.one_mulVec, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct]
  simp [inner_self_eq_norm_sq_to_K, hM.eigenvectorBasis.orthonormal.1 i]

theorem eigenvalues_self (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (i : ι) :
    RelativeBounds.eigenvalues A A i = 1 :=
  eigenvalues_eq_one_of_eq_one _ (RelativeBounds.relativeCovariance_posDef A A).isHermitian
    (relativeCovariance_self A) i

theorem covarianceErrorSq_self (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    RelativeBounds.covarianceErrorSq A A = 0 := by
  simp [RelativeBounds.covarianceErrorSq_spectral, eigenvalues_self]

omit [DecidableEq ι] in
theorem displacementSq_self (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) :
    RelativeBounds.displacementSq A m m = 0 := by
  simp [RelativeBounds.displacementSq, RelativeGaussian.relativeOffset]

/-- Every Gaussian is an exact covering reference for itself, with any `Δ ≥ 1`. -/
theorem exact_reference_coverage (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (m : ι → ℝ) (Δ : ℝ) (hΔ : 1 ≤ Δ) :
    GaussianLearner.Coverage A A m m Δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simpa [eigenvalues_self] using hΔ
  · intro i
    simpa [eigenvalues_self] using hΔ
  · rw [covarianceErrorSq_self]
    exact sq_nonneg Δ
  · rw [displacementSq_self]
    positivity

/-- The standard Gaussian is a concrete instance of exact coverage at `Δ = 1`. -/
theorem standard_gaussian_coverage :
    GaussianLearner.Coverage (LinearEquiv.refl ℝ (ι → ℝ))
      (LinearEquiv.refl ℝ (ι → ℝ)) 0 0 1 :=
  exact_reference_coverage _ _ _ le_rfl

section ExactReferenceList

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A complete default-learner application with one exact reference per target
component. No coverage, approximation, concentration, or optimizer certificate
is an input. The reference list must still be fixed before the IID fitting data.
The conclusion bounds outer probability, as in the general learner theorem. -/
theorem exact_references_fit_tv_failure_default
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (sample : Fin (GaussianLearner.sampleCount (J := I) (ι := ι)
      (GaussianLearner.degree ε 1) ε δ) → Ω → ι → ℝ)
    (hindep : iIndepFun sample P) (hmeas : ∀ i, AEMeasurable (sample i) P)
    (hlaw : ∀ i, P.map (sample i) =
      (GaussianLearner.targetDensity w hw hsum A m).toMeasure) :
    P.real {ω | ε < Distances.tv (GaussianLearner.targetDensity w hw hsum A m)
      (GaussianLearner.learnedDensity A m (GaussianLearner.degree ε 1) ε hε hε1
        (fun i => sample i ω)
        (GaussianLearner.iterationCount (J := I) (ι := ι)
          (GaussianLearner.degree ε 1) ε))} ≤ δ := by
  exact GaussianLearner.fit_tv_failure_default w hw hsum A m A m id 1 le_rfl
    (fun i => exact_reference_coverage (A i) (m i) 1 le_rfl)
    ε hε hε1 δ hδ sample hindep hmeas hlaw

end ExactReferenceList

end GMM.GaussianExamples

end

/-! ## ModelRejection -/
/-!
# Rejection certificates for the actual fitted PSD density

The domination constant is the actual product JN. It is derived from the
proved model envelope, including both smoothing floors. The accepted proposal
measure and its normalized law are then specialized to this model.

Independent repeated acceptance events also give a measurable first-success
index. Its geometric pushforward law, almost-sure termination, and expected
proposal count are proved from finite independence identities.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace GMM.ModelRejection

variable {X J N : Type*} [MeasurableSpace X] [Fintype J] [Fintype N]
  [DecidableEq N] [Nonempty J] [Nonempty N] {μ : Measure X}

def multiplier : ℝ := (Fintype.card J : ℝ) * (Fintype.card N : ℝ)

omit [DecidableEq N] in
theorem multiplier_ge_one : 1 ≤ multiplier (J := J) (N := N) := by
  have hJ : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card J))
  have hN : (1 : ℝ) ≤ Fintype.card N := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card N))
  unfold multiplier
  nlinarith

omit [DecidableEq N] in
theorem multiplier_pos : 0 < multiplier (J := J) (N := N) :=
  lt_of_lt_of_le zero_lt_one multiplier_ge_one

/-- The fitted model's envelope domination is proved from PSD trace control
and the normalized reference mixture, rather than supplied as an assumption. -/
theorem fittedDensity_le_envelope (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (x : X) :
    R.fittedDensity A γ hγ hγ' x ≤ multiplier (J := J) (N := N) * R.envelopeDensity x :=
  smooth_le_envelope hγ hγ' multiplier_ge_one R.envelopeDensity.nonneg
    (R.rawDensity_le_envelope A) (R.referenceDensity_le_envelope A) x

def fittedAcceptance (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) : X → ℝ :=
  Rejection.acceptance (R.fittedDensity A γ hγ hγ') R.envelopeDensity
    (multiplier (J := J) (N := N))

theorem fittedAcceptance_bounds (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) (x : X) :
    0 ≤ fittedAcceptance R A γ hγ hγ' x ∧ fittedAcceptance R A γ hγ hγ' x ≤ 1 :=
  Rejection.acceptance_bounds _ _ (multiplier_pos (J := J) (N := N)) (R.envelopeDensity_pos href)
    (fittedDensity_le_envelope R A γ hγ hγ') x

/-- The accepted part of one actual model proposal has precisely this law. -/
theorem fitted_acceptedMeasure_eq (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) :
    Rejection.acceptedMeasure (R.fittedDensity A γ hγ hγ') R.envelopeDensity
        (multiplier (J := J) (N := N)) =
      ENNReal.ofReal (multiplier (J := J) (N := N))⁻¹ • (R.fittedDensity A γ hγ hγ').toMeasure := by
  simpa only [ENNReal.ofReal_inv_of_pos (multiplier_pos (J := J) (N := N))] using
    Rejection.acceptedMeasure_eq (R.fittedDensity A γ hγ hγ') R.envelopeDensity
      (multiplier_pos (J := J) (N := N)) (R.envelopeDensity_pos href)

theorem fitted_normalized_acceptedMeasure (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) :
    ENNReal.ofReal (multiplier (J := J) (N := N)) •
      Rejection.acceptedMeasure (R.fittedDensity A γ hγ hγ') R.envelopeDensity
        (multiplier (J := J) (N := N)) = (R.fittedDensity A γ hγ hγ').toMeasure :=
  Rejection.normalized_acceptedMeasure _ _ (multiplier_pos (J := J) (N := N)) (R.envelopeDensity_pos href)

theorem fitted_acceptance_probability (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) :
    (Rejection.acceptedMeasure (R.fittedDensity A γ hγ hγ') R.envelopeDensity
      (multiplier (J := J) (N := N))).real Set.univ =
      1 / ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) := by
  simpa only [multiplier, one_div] using
    Rejection.acceptance_probability (R.fittedDensity A γ hγ hγ') R.envelopeDensity
      (multiplier_pos (J := J) (N := N)) (R.envelopeDensity_pos href)

theorem fitted_average_acceptance (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x) :
    (∫ x, fittedAcceptance R A γ hγ hγ' x ∂R.envelopeDensity.toMeasure) =
      1 / ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) := by
  simpa only [fittedAcceptance, multiplier, one_div] using
    Rejection.average_acceptance (R.fittedDensity A γ hγ hγ') R.envelopeDensity
      (multiplier_pos (J := J) (N := N)) (R.envelopeDensity_pos href)

omit [DecidableEq N] in
/-- Expected proposals under the corresponding geometric count law. The
`RejectionProcess` results below identify the actual first-success count. -/
theorem geometric_expected_proposals :
    (∫ n : ℕ, (n : ℝ) + 1 ∂geometricMeasure
      (Rejection.successProbability (multiplier (J := J) (N := N)) multiplier_ge_one)) =
      (Fintype.card J : ℝ) * (Fintype.card N : ℝ) :=
  Rejection.geometric_proposalCount_expectation _ multiplier_ge_one

omit [DecidableEq N] in
theorem geometric_expected_cost (proposalCost evaluationCost : ℝ) :
    (∫ n : ℕ, (proposalCost + (Fintype.card J : ℝ) * evaluationCost) * ((n : ℝ) + 1)
      ∂geometricMeasure (Rejection.successProbability (multiplier (J := J) (N := N))
        multiplier_ge_one)) =
      (Fintype.card J : ℝ) * (Fintype.card N : ℝ) * proposalCost +
        (Fintype.card J : ℝ) ^ 2 * (Fintype.card N : ℝ) * evaluationCost := by
  rw [Rejection.expected_trial_cost]
  exact Rejection.expanded_model_cost _ _ _ _

/-- The same acceptance bounds for the actual finite-iteration learner output. -/
theorem learned_acceptance_bounds {n : ℕ} (R : OrthonormalReferences μ J N)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (sample : Fin n → X) (T : ℕ)
    (href : ∀ j x, 0 < R.reference j x) (x : X) :
    0 ≤ Rejection.acceptance (Learner.learnedDensity R ε hε hε1 sample T) R.envelopeDensity
      (multiplier (J := J) (N := N)) x ∧
    Rejection.acceptance (Learner.learnedDensity R ε hε hε1 sample T) R.envelopeDensity
      (multiplier (J := J) (N := N)) x ≤ 1 :=
  fittedAcceptance_bounds R (Learner.fittedParameter R ε hε hε1 sample T)
    (Budget.gamma ε) (Budget.gamma_pos hε).le
    ((Budget.gamma_le_quarter hε.le hε1).trans (by norm_num)) href x

/-- Exact target law after accepting a proposal for the actual learned density. -/
theorem learned_normalized_acceptedMeasure {n : ℕ} (R : OrthonormalReferences μ J N)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (sample : Fin n → X) (T : ℕ)
    (href : ∀ j x, 0 < R.reference j x) :
    ENNReal.ofReal (multiplier (J := J) (N := N)) •
      Rejection.acceptedMeasure (Learner.learnedDensity R ε hε hε1 sample T) R.envelopeDensity
        (multiplier (J := J) (N := N)) = (Learner.learnedDensity R ε hε hε1 sample T).toMeasure :=
  Rejection.normalized_acceptedMeasure _ _ (multiplier_pos (J := J) (N := N)) (R.envelopeDensity_pos href)

theorem learned_acceptance_probability {n : ℕ} (R : OrthonormalReferences μ J N)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (sample : Fin n → X) (T : ℕ)
    (href : ∀ j x, 0 < R.reference j x) :
    (Rejection.acceptedMeasure (Learner.learnedDensity R ε hε hε1 sample T) R.envelopeDensity
      (multiplier (J := J) (N := N))).real Set.univ =
      1 / ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) := by
  simpa only [multiplier, one_div] using
    Rejection.acceptance_probability (Learner.learnedDensity R ε hε hε1 sample T) R.envelopeDensity
      (multiplier_pos (J := J) (N := N)) (R.envelopeDensity_pos href)

end GMM.ModelRejection

namespace GMM.RejectionProcess

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The event that the first accepted trial has index n (starting at zero). -/
def firstSuccessEvent (success : ℕ → Set Ω) (n : ℕ) : Set Ω := disjointed success n

theorem firstSuccessEvent_measurable (success : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (success n)) (n : ℕ) :
    MeasurableSet (firstSuccessEvent success n) := MeasurableSet.disjointed hs n

/-- The finite joint probabilities of independent repeated acceptance events
imply the actual first-success event probabilities. -/
theorem firstSuccessEvent_probability (success : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (success n)) (hindep : iIndepSet success P)
    (p : ENNReal) (hp : ∀ n, P (success n) = p) (n : ℕ) :
    P (firstSuccessEvent success n) = (1 - p) ^ n * p := by
  let f : ℕ → Set Ω := fun k => if k = n then success k else (success k)ᶜ
  have hevent : firstSuccessEvent success n = ⋂ k ∈ Finset.range (n + 1), f k := by
    ext ω
    simp only [firstSuccessEvent, disjointed_eq_inter_compl, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
    constructor
    · rintro ⟨hn, hearlier⟩ k hk
      dsimp [f]
      by_cases hkn : k = n
      · simpa [hkn] using hn
      · simpa [hkn] using hearlier k (by omega)
    · intro hall
      constructor
      · have hh := hall n (by omega)
        simpa [f] using hh
      · intro k hk
        have hh := hall k (by omega)
        simpa [f, show k ≠ n by omega] using hh
  have hgen : ∀ k ∈ Finset.range (n + 1),
      MeasurableSet[MeasurableSpace.generateFrom {success k}] (f k) := by
    intro k _
    have hbasic : MeasurableSet[MeasurableSpace.generateFrom {success k}] (success k) :=
      MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
    dsimp [f]
    split_ifs
    · exact hbasic
    · exact hbasic.compl
  rw [hevent, (iIndepSet_iff success P).mp hindep _ hgen, Finset.prod_range_succ]
  have hprod : (∏ k ∈ Finset.range n, P (f k)) = (1 - p) ^ n := by
    calc
      _ = ∏ _k ∈ Finset.range n, (1 - p) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkn : k ≠ n := by have := Finset.mem_range.mp hk; omega
        change P (if k = n then success k else (success k)ᶜ) = 1 - p
        rw [ite_eq_right hkn, prob_compl_eq_one_sub (hs k), hp k]
      _ = _ := by simp
  rw [hprod]
  simp only [f, ite_eq_left rfl, hp n]

/-- The count submeasure is constructed from the actual disjoint first-success
events of the trial process. It is not postulated to be geometric. -/
def firstSuccessCountMeasure (success : ℕ → Set Ω) : Measure ℕ :=
  Measure.sum (fun n => P (firstSuccessEvent success n) • Measure.dirac n)

theorem firstSuccessCountMeasure_eq_geometric (success : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (success n)) (hindep : iIndepSet success P)
    (M : ℝ) (hM : 1 ≤ M) (hp : ∀ n, P (success n) = ENNReal.ofReal M⁻¹) :
    firstSuccessCountMeasure P success = geometricMeasure (Rejection.successProbability M hM) := by
  rw [firstSuccessCountMeasure, geometricMeasure_eq (Rejection.successProbability_ne_zero M hM)]
  congr 1
  funext n
  rw [firstSuccessEvent_probability P success hs hindep _ hp n]
  congr 1
  have hM0 : 0 < M := by linarith
  have hr0 : 0 ≤ 1 - M⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hM)
  have he : (1 : ENNReal) - ENNReal.ofReal M⁻¹ = ENNReal.ofReal (1 - M⁻¹) := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_sub 1 (inv_nonneg.mpr hM0.le)).symm
  rw [he, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (pow_nonneg hr0 _)]
  rfl

/-- Independent trials with positive success probability terminate almost
surely; the proof sums their disjoint first-success events. -/
theorem eventual_success_probability_one (success : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (success n)) (hindep : iIndepSet success P)
    (M : ℝ) (hM : 1 ≤ M) (hp : ∀ n, P (success n) = ENNReal.ofReal M⁻¹) :
    P (⋃ n, success n) = 1 := by
  have hm : firstSuccessCountMeasure P success Set.univ = 1 := by
    rw [firstSuccessCountMeasure_eq_geometric P success hs hindep M hM hp]
    exact measure_univ
  rw [firstSuccessCountMeasure, Measure.sum_apply _ MeasurableSet.univ] at hm
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one] at hm
  rw [← iUnion_disjointed, measure_iUnion (disjoint_disjointed success)
    (MeasurableSet.disjointed hs)]
  exact hm

/-- The expected proposal count for the count law derived from the actual
independent trial events, including the accepted proposal. -/
theorem repeated_trials_expected_proposals (success : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (success n)) (hindep : iIndepSet success P)
    (M : ℝ) (hM : 1 ≤ M) (hp : ∀ n, P (success n) = ENNReal.ofReal M⁻¹) :
    (∫ n : ℕ, (n : ℝ) + 1 ∂firstSuccessCountMeasure P success) = M := by
  rw [firstSuccessCountMeasure_eq_geometric P success hs hindep M hM hp]
  exact Rejection.geometric_proposalCount_expectation M hM

/-- The actual first successful index. The value zero on nonterminating paths
is harmless because those paths have proved probability zero. -/
def firstSuccessIndex (success : ℕ → Set Ω) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ n, ω ∈ success n then Nat.find h else 0

omit [MeasurableSpace Ω] in
theorem firstSuccessIndex_preimage (success : ℕ → Set Ω) (n : ℕ) :
    firstSuccessIndex success ⁻¹' {n} = firstSuccessEvent success n ∪
      (if n = 0 then (⋃ k, success k)ᶜ else ∅) := by
  classical
  ext ω
  by_cases he : ∃ k, ω ∈ success k
  · simp [firstSuccessIndex, he, firstSuccessEvent, disjointed_eq_inter_compl,
      Nat.find_eq_iff]
  · have hnot : ω ∉ firstSuccessEvent success n := by
      intro h
      exact he ⟨n, disjointed_subset success n h⟩
    have hall : ∀ k, ω ∉ success k := not_exists.mp he
    simp [firstSuccessIndex, hnot, eq_comm, hall]

theorem firstSuccessIndex_measurable (success : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (success n)) : Measurable (firstSuccessIndex success) := by
  apply measurable_to_countable'
  intro n
  rw [firstSuccessIndex_preimage]
  apply (firstSuccessEvent_measurable success hs n).union
  split_ifs
  · exact (MeasurableSet.iUnion hs).compl
  · exact MeasurableSet.empty

/-- Identification of the actual first-success random variable with the
geometric distribution, derived from independence rather than assumed. -/
theorem firstSuccessIndex_map_eq_geometric (success : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (success n)) (hindep : iIndepSet success P)
    (M : ℝ) (hM : 1 ≤ M) (hp : ∀ n, P (success n) = ENNReal.ofReal M⁻¹) :
    P.map (firstSuccessIndex success) = geometricMeasure (Rejection.successProbability M hM) := by
  have hz : P (⋃ k, success k)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hs),
      eventual_success_probability_one P success hs hindep M hM hp, tsub_self]
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (firstSuccessIndex_measurable success hs) (measurableSet_singleton n),
    firstSuccessIndex_preimage]
  have hnull : P (if n = 0 then (⋃ k, success k)ᶜ else ∅) = 0 := by
    split_ifs
    · exact hz
    · exact measure_empty
  have hunion : P (firstSuccessEvent success n ∪
      (if n = 0 then (⋃ k, success k)ᶜ else ∅)) = P (firstSuccessEvent success n) := by
    apply le_antisymm
    · exact (measure_union_le _ _).trans_eq (by rw [hnull, add_zero])
    · exact measure_mono Set.subset_union_left
  rw [hunion, ← firstSuccessCountMeasure_eq_geometric P success hs hindep M hM hp,
    firstSuccessCountMeasure, Measure.sum_smul_dirac_singleton]

/-- Expected proposals for the actual first-success stopping rule. -/
theorem firstSuccessIndex_expected_proposals (success : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (success n)) (hindep : iIndepSet success P)
    (M : ℝ) (hM : 1 ≤ M) (hp : ∀ n, P (success n) = ENNReal.ofReal M⁻¹) :
    (∫ ω, (firstSuccessIndex success ω : ℝ) + 1 ∂P) = M := by
  calc
    _ = ∫ n : ℕ, (n : ℝ) + 1 ∂P.map (firstSuccessIndex success) :=
      (integral_map (firstSuccessIndex_measurable success hs).aemeasurable (by fun_prop)).symm
    _ = M := by
      rw [firstSuccessIndex_map_eq_geometric P success hs hindep M hM hp]
      exact Rejection.geometric_proposalCount_expectation M hM

end GMM.RejectionProcess

namespace GMM.ModelRejection

variable {X J N Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  [Fintype J] [Fintype N] [DecidableEq N] [Nonempty J] [Nonempty N]
  {μ : Measure X} (P : Measure Ω) [IsProbabilityMeasure P]

/-- Actual model first-success count and almost-sure termination for independent
repeated acceptance events with the certified one-proposal acceptance law. -/
theorem fitted_repeated_trials (R : OrthonormalReferences μ J N) (A : Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (href : ∀ j x, 0 < R.reference j x)
    (success : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (success n))
    (hindep : iIndepSet success P)
    (htrial : ∀ n, P (success n) =
      Rejection.acceptedMeasure (R.fittedDensity A γ hγ hγ') R.envelopeDensity
        (multiplier (J := J) (N := N)) Set.univ) :
    P (⋃ n, success n) = 1 ∧
    P.map (RejectionProcess.firstSuccessIndex success) =
      geometricMeasure (Rejection.successProbability (multiplier (J := J) (N := N))
        multiplier_ge_one) ∧
    (∫ ω, (RejectionProcess.firstSuccessIndex success ω : ℝ) + 1 ∂P) =
      (Fintype.card J : ℝ) * (Fintype.card N : ℝ) := by
  have hp (n : ℕ) : P (success n) = ENNReal.ofReal (multiplier (J := J) (N := N))⁻¹ := by
    rw [htrial n, fitted_acceptedMeasure_eq R A γ hγ hγ' href]
    simp
  have hprobs (n : ℕ) : P (success n) = ENNReal.ofReal ((multiplier (J := J) (N := N))⁻¹) := by
    rw [hp n, ENNReal.ofReal_inv_of_pos (multiplier_pos (J := J) (N := N))]
  exact ⟨RejectionProcess.eventual_success_probability_one P success hs hindep _ multiplier_ge_one hprobs,
    RejectionProcess.firstSuccessIndex_map_eq_geometric P success hs hindep _ multiplier_ge_one hprobs,
    RejectionProcess.firstSuccessIndex_expected_proposals P success hs hindep _ multiplier_ge_one hprobs⟩

end GMM.ModelRejection

end

