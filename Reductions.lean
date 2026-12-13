module

public import Extras
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! ## StrongOracle -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical
namespace GMM.ListReduction
variable {Ω J X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem from_strong_contamination_for {m : ℕ} {Y D : Type*} [DecidableEq Y]
    (data : Ω → D) (clean observed : D → Fin m → Y) (valid : Set D)
    (budget : ℝ) (hbudget : 0 ≤ budget)
    (run : Ω → (Fin m → Y) → J → X) (good : X → Prop)
    (hkeep : ∀ d ∈ valid,
      ((Finset.univ.filter fun t => observed d t ≠ clean d t).card : ℝ) ≤ budget)
    (admissible : (D → Fin m → Y) → Prop)
    (hfallback : admissible (valid.piecewise observed clean))
    (horacle : ∀ y : D → Fin m → Y, admissible y →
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
  refine (measureReal_mono ?_).trans (horacle y hfallback hy)
  rintro ω ⟨h,hv⟩
  change data ω ∈ valid at hv
  simpa only [Set.mem_ofPred_eq, y, ite_eq_left hv] using h


end GMM.ListReduction

end

/-! ## IndependentGram -/
/-!
# Gram concentration for independent observations

The only distributional inputs in the final bound are the population tensor
moment, its polynomial SOS upper bound and a raw moment of the Euclidean norm.
Second moments of tensor entries and cancellation of cross terms are derived.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GMM.Anchors

variable {U ι Ω A : Type*} [Fintype ι] [Fintype A] [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A componentwise Cauchy estimate usable with only a raw norm moment. -/
theorem entry_abs_bound (E : A → A → ℝ) (i j : A) :
    |E i j| ≤ 1 + frobSq E := by
  classical
  have ht : E i j ^ 2 ≤ frobSq E := by
    exact (Finset.single_le_sum (f := fun k => E i k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, E l k ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  nlinarith [sq_abs (E i j), sq_nonneg (|E i j| - 1)]

omit [IsProbabilityMeasure P] in
theorem independent_dot_zero (X Y : Ω → A → A → ℝ)
    (hx : ∀ i j, Integrable (fun ω => X ω i j) P)
    (hy : ∀ i j, Integrable (fun ω => Y ω i j) P)
    (hxy : ∀ i j, IndepFun (fun ω => X ω i j) (fun ω => Y ω i j) P)
    (hmean : ∀ i j, (∫ ω, X ω i j ∂P) = 0) :
    Integrable (fun ω => gramDot (X ω) (Y ω)) P ∧
    (∫ ω, gramDot (X ω) (Y ω) ∂P) = 0 := by
  have hi (i j : A) : Integrable (fun ω => X ω i j * Y ω i j) P :=
    (hxy i j).integrable_mul (hx i j) (hy i j)
  have hr (i : A) : Integrable (fun ω => ∑ j, X ω i j * Y ω i j) P :=
    integrable_finsetSum _ fun j _ => hi i j
  unfold gramDot
  refine ⟨integrable_finsetSum _ (fun i _ => hr i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hr i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_eq_zero
  intro j _
  rw [(hxy i j).integral_fun_mul_eq_mul_integral (hx i j).aestronglyMeasurable
      (hy i j).aestronglyMeasurable, hmean, zero_mul]

omit [IsProbabilityMeasure P] in
theorem expected_gram_dot (X : Ω → A → A → ℝ) (G : A → A → ℝ)
    (hx : ∀ i j, Integrable (fun ω => X ω i j) P)
    (hmean : ∀ i j, (∫ ω, X ω i j ∂P) = G i j) :
    Integrable (fun ω => gramDot (X ω) G) P ∧
    (∫ ω, gramDot (X ω) G ∂P) = frobSq G := by
  have hi (i j : A) : Integrable (fun ω => X ω i j * G i j) P :=
    (hx i j).mul_const (G i j)
  have hr (i : A) : Integrable (fun ω => ∑ j, X ω i j * G i j) P :=
    integrable_finsetSum _ fun j _ => hi i j
  unfold gramDot frobSq
  refine ⟨integrable_finsetSum _ (fun i _ => hr i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hr i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const, hmean, pow_two]

theorem outerTensor_measurable (μ : V ι) (h : ℕ) (i j : Fin h → ι) :
    Measurable (fun z : V ι => outerTensor (z-μ) h i j) := by
  have hc : Continuous (fun z : V ι => outerTensor (z-μ) h i j) := by
    unfold outerTensor tensorCoord
    fun_prop
  exact hc.measurable

/-- On any fixed nonempty set of independent draws the empirical
certificate fails with probability at most M / (|s| t²). -/
theorem independent_empirical_certificate_failure
    (X : U → Ω → V ι) (μ : V ι) (s : Finset U) (hs : s.Nonempty)
    (h : ℕ) (G : (Fin h → ι) → (Fin h → ι) → ℝ)
    {b B M t : ℝ} (ht : 0 < t)
    (hpop : SOS (MvPolynomial.C b * radiusPoly ι ^ h - gramForm (tensorPoly ι h) G))
    (hbudget : b + t ≤ B ^ (2*h))
    (hmeas : ∀ a, Measurable (X a))
    (hind : ∀ a c, a ≠ c → IndepFun (X a) (X c) P)
    (hraw : ∀ a, Integrable (fun ω => ‖X a ω - μ‖ ^ (4*h)) P)
    (hmoment : ∀ a, (∫ ω, ‖X a ω - μ‖ ^ (4*h) ∂P) ≤ M)
    (hmean : ∀ a i j, (∫ ω, outerTensor (X a ω - μ) h i j ∂P) = G i j) :
    P.real {ω | ¬ Certified (fun a => X a ω) μ s B h} ≤ M / s.card / t^2 := by
  let x : Ω → U → V ι := fun ω a => X a ω
  let Z := centeredGram x μ h G
  let F := fun (a : U) (ω : Ω) => outerTensor (X a ω - μ) h
  have hm (a : U) (i j : Fin h → ι) : Measurable (fun ω => F a ω i j) :=
    (outerTensor_measurable μ h i j).comp (hmeas a)
  have hF (a : U) (i j : Fin h → ι) : Integrable (fun ω => F a ω i j) P := by
    apply ((integrable_const (1:ℝ)).add (hraw a)).mono' (hm a i j).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    change |F a ω i j| ≤ 1 + ‖X a ω - μ‖ ^ (4*h)
    rw [← outer_frobSq]
    exact entry_abs_bound (F a ω) i j
  have hZ (a : U) (i j : Fin h → ι) : Integrable (fun ω => Z a ω i j) P :=
    (hF a i j).sub (integrable_const _)
  have hzero (a : U) (i j : Fin h → ι) : (∫ ω, Z a ω i j ∂P) = 0 := by
    change (∫ ω, F a ω i j - G i j ∂P) = 0
    rw [integral_sub (hF a i j) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact sub_eq_zero.mpr (hmean a i j)
  have hlin (a : U) := expected_gram_dot (F a) G (hF a) (hmean a)
  have ho (a c : U) (hne : a ≠ c) :
      Integrable (fun ω => gramDot (Z a ω) (Z c ω)) P ∧
      (∫ ω, gramDot (Z a ω) (Z c ω) ∂P) = 0 := by
    apply independent_dot_zero (Z a) (Z c) (hZ a) (hZ c) _ (hzero a)
    intro i j
    have hf : Measurable (fun z : V ι => outerTensor (z - μ) h i j - G i j) :=
      (outerTensor_measurable μ h i j).sub measurable_const
    exact (hind a c hne).comp hf hf
  have hdiag (a : U) : Integrable (fun ω => gramDot (Z a ω) (Z a ω)) P := by
    simp_rw [gramDot_self]
    change Integrable (fun ω => frobSq (fun i j => F a ω i j - G i j)) P
    simp_rw [centered_square]
    have hfi : Integrable (fun ω => frobSq (F a ω)) P := by
      simp only [F, outer_frobSq]
      exact hraw a
    exact (hfi.sub ((hlin a).1.const_mul 2)).add (integrable_const _)
  have hstat : Measurable (fun ω => frobSq (gramError (x ω) μ s h G)) := by
    change Measurable (fun ω => ∑ i, ∑ j,
      ((s.card : ℝ)⁻¹ * (∑ a ∈ s, F a ω i j) - G i j)^2)
    fun_prop
  refine empirical_certificate_failure x μ s hs h G ht hpop hbudget hstat ?_ ?_ ?_
  · intro a c
    by_cases hne : a = c
    · subst c
      exact hdiag a
    · exact (ho a c hne).1
  · intro a c hne
    exact (ho a c hne).2
  · intro a
    exact (centered_outer_variance (fun ω => X a ω - μ) h G (hraw a)
      (hlin a).1 (hlin a).2).trans (hmoment a)

end GMM.Anchors

end

/-! ## Whitening -/
/-!
# From raw covariance guesses to Gaussian references

The transform used by the learner maps inputs to standard coordinates.
Its inverse has matrix U diag(√c) Uᵀ, with c the clipped eigenvalues of
the symmetric part of the input. Both maps are independent of the choice
of eigenbasis. The learner accepts every real matrix as a guess, including
singular, indefinite and nonsymmetric ones.
-/

noncomputable section

open Matrix
open scoped BigOperators
namespace GMM.Whitening

open WellConditioned

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An invertible matrix pair, acting on the coordinates used by the learner. -/
def inversePair (F R : Matrix ι ι ℝ) (hl : R * F = 1) (hr : F * R = 1) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun := F.mulVec
  invFun := R.mulVec
  left_inv x := by rw [Matrix.mulVec_mulVec, hl, Matrix.one_mulVec]
  right_inv x := by rw [Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add _ _ _
  map_smul' r x := Matrix.mulVec_smul _ _ _

theorem covariance_inversePair (F R : Matrix ι ι ℝ) (hl : R * F = 1) (hr : F * R = 1) :
    covariance (inversePair F R hl hr) = R * R.transpose := by
  have he : (inversePair F R hl hr).symm.toLinearMap = Matrix.toLin' R := by
    apply LinearMap.ext
    intro x
    rfl
  unfold covariance whitening RelativeGaussian.relativeCovariance
  rw [he, LinearMap.toMatrix'_toLin']

private theorem diag_cancel (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    diagonal r * diagonal (fun i => (r i)⁻¹) = 1 ∧
    diagonal (fun i => (r i)⁻¹) * diagonal r = 1 := by
  constructor
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [(hr i).ne']
    · simp [h]
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [(hr i).ne']
    · simp [h]

/-- Symmetric standardization, with r denoting the positive standard
deviations along the columns of the orthonormal eigenbasis U. -/
def scaledBasis (U : Matrix ι ι ℝ) (r : ι → ℝ)
    (hu : U.transpose * U = 1) (hv : U * U.transpose = 1) (hr : ∀ i, 0 < r i) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  inversePair (U * diagonal (fun i => (r i)⁻¹) * U.transpose)
    (U * diagonal r * U.transpose)
    (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U.transpose U, hu,
        Matrix.mul_one, Matrix.mul_assoc U, (diag_cancel r hr).1, Matrix.mul_one, hv])
    (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U.transpose U, hu,
        Matrix.mul_one, Matrix.mul_assoc U, (diag_cancel r hr).2, Matrix.mul_one, hv])

theorem covariance_scaledBasis (U : Matrix ι ι ℝ) (r : ι → ℝ)
    (hu : U.transpose * U = 1) (hv : U * U.transpose = 1) (hr : ∀ i, 0 < r i) :
    covariance (scaledBasis U r hu hv hr) =
      U * diagonal (fun i => r i ^ 2) * U.transpose := by
  unfold scaledBasis
  have hR : (U * diagonal r * U.transpose).transpose = U * diagonal r * U.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [covariance_inversePair, hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ U.transpose U, hu, Matrix.mul_one, Matrix.mul_assoc U,
    Matrix.diagonal_mul_diagonal]
  simp only [pow_two]

/-- Whitening of a covariance candidate after eigenvalue clipping. -/
def ofClip (U : Matrix ι ι ℝ) (m : ι → ℝ)
    (hu : U.transpose * U = 1) (hv : U * U.transpose = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  scaledBasis U (fun i => Real.sqrt (Clipping.clip a b (m i))) hu hv
    (fun i => Real.sqrt_pos.mpr (ha.trans_le (Clipping.clip_mem hab (m i)).1))

theorem covariance_ofClip (U : Matrix ι ι ℝ) (m : ι → ℝ)
    (hu : U.transpose * U = 1) (hv : U * U.transpose = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    covariance (ofClip U m hu hv ha hab) =
      U * diagonal (fun i => Clipping.clip a b (m i)) * U.transpose := by
  unfold ofClip
  rw [covariance_scaledBasis]
  have hsq : (fun i => Real.sqrt (Clipping.clip a b (m i)) ^ 2) =
      (fun i => Clipping.clip a b (m i)) := by
    funext i
    exact Real.sq_sqrt (ha.le.trans (Clipping.clip_mem hab (m i)).1)
  rw [hsq]

theorem band_ofClip (U : Matrix ι ι ℝ) (m : ι → ℝ)
    (hu : U.transpose * U = 1) (hv : U * U.transpose = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    InBand (covariance (ofClip U m hu hv ha hab)) a b := by
  rw [covariance_ofClip]
  exact Clipping.band_of_clip U m hv hab

def basisMatrix (M : Matrix ι ι ℝ) (hM : M.IsHermitian) : Matrix ι ι ℝ :=
  hM.eigenvectorUnitary

theorem basis_left (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    (basisMatrix M hM).transpose * basisMatrix M hM = 1 := by
  have he : (basisMatrix M hM).transpose = star (basisMatrix M hM) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [he, basisMatrix, Unitary.coe_star_mul_self]

theorem basis_right (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    basisMatrix M hM * (basisMatrix M hM).transpose = 1 := by
  have he : (basisMatrix M hM).transpose = star (basisMatrix M hM) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [he, basisMatrix, ← Unitary.coe_star, Unitary.coe_mul_star_self]

theorem diagonalization (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    M = basisMatrix M hM * diagonal hM.eigenvalues * (basisMatrix M hM).transpose := by
  have he : (basisMatrix M hM).transpose = star (basisMatrix M hM) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [he]
  simpa only [basisMatrix, Unitary.conjStarAlgAut_apply, Function.comp_def,
    RCLike.ofReal_real_eq_id, id_eq] using hM.spectral_theorem

def ofSymmetric (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  ofClip (basisMatrix M hM) hM.eigenvalues (basis_left M hM) (basis_right M hM) ha hab

theorem band_ofSymmetric (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    InBand (covariance (ofSymmetric M hM ha hab)) a b :=
  band_ofClip (basisMatrix M hM) hM.eigenvalues (basis_left M hM) (basis_right M hM) ha hab

omit [DecidableEq ι] in
theorem frob_sub_comm (Q S : Matrix ι ι ℝ) : frobSq (Q - S) = frobSq (S - Q) := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply]
  ring

theorem error_ofSymmetric (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {Q : Matrix ι ι ℝ} (hQ : InBand Q a b) :
    frobSq (Q - covariance (ofSymmetric M hM ha hab)) ≤ frobSq (Q - M) := by
  have hp := Clipping.pythagoras (basisMatrix M hM) M Q hM.eigenvalues
    (basis_left M hM) (basis_right M hM) (diagonalization M hM) hQ
  dsimp only at hp
  rw [frob_sub_comm Q, frob_sub_comm Q M, ofSymmetric, covariance_ofClip]
  refine le_trans (le_add_of_nonneg_left ?_) hp
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Equality in the nearest-point bound forces the competitor to be the
clipped estimate. This holds even when the input has repeated eigenvalues. -/
theorem unique_ofSymmetric (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {Q : Matrix ι ι ℝ} (hQ : InBand Q a b)
    (hopt : frobSq (M - Q) ≤ frobSq (M - covariance (ofSymmetric M hM ha hab))) :
    Q = covariance (ofSymmetric M hM ha hab) := by
  let S := covariance (ofSymmetric M hM ha hab)
  have hp : frobSq (M - S) + frobSq (S - Q) ≤ frobSq (M - Q) := by
    unfold S ofSymmetric
    rw [covariance_ofClip]
    exact Clipping.pythagoras (basisMatrix M hM) M Q hM.eigenvalues
      (basis_left M hM) (basis_right M hM) (diagonalization M hM) hQ
  change frobSq (M - Q) ≤ frobSq (M - S) at hopt
  have hz : frobSq (S - Q) ≤ 0 := by linarith
  change Q = S
  ext i j
  have he : (S i j - Q i j)^2 ≤ 0 := by
    calc
      _ ≤ ∑ k, (S i k - Q i k)^2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ frobSq (S - Q) :=
        Finset.single_le_sum (f := fun a => ∑ k, (S a k - Q a k)^2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      _ ≤ 0 := hz
  by_contra hne
  exact (not_lt_of_ge he) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))

def symmetrize (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (M i j + M j i) / 2

omit [Fintype ι] [DecidableEq ι] in
theorem symmetrize_isHermitian (M : Matrix ι ι ℝ) : (symmetrize M).IsHermitian := by
  show (symmetrize M).conjTranspose = symmetrize M
  ext i j
  simp only [symmetrize, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  ring

omit [DecidableEq ι] in
theorem symmetrize_error (M Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian) :
    frobSq (symmetrize M - Q) ≤ frobSq (M - Q) := by
  have hh : 2 * frobSq (symmetrize M - Q) ≤
      frobSq (M - Q) + frobSq (M - Q).transpose := by
    unfold frobSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hs : Q j i = Q i j := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hQ.eq i) j
    simp only [symmetrize, Matrix.sub_apply, Matrix.of_apply, Matrix.transpose_apply, hs]
    nlinarith only [sq_nonneg (M i j - M j i)]
  rw [frobSq_transpose] at hh
  linarith only [hh]

/-- The reference depends only on the raw estimate and public bounds. -/
def fromMatrix (M : Matrix ι ι ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  ofSymmetric (symmetrize M) (symmetrize_isHermitian M) ha hab

theorem fromMatrix_spec (M Q : Matrix ι ι ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hQ : Q.IsHermitian) (hband : InBand Q a b) :
    InBand (covariance (fromMatrix M ha hab)) a b ∧
    frobSq (Q - covariance (fromMatrix M ha hab)) ≤ frobSq (M - Q) := by
  refine ⟨band_ofSymmetric (symmetrize M) (symmetrize_isHermitian M) ha hab, ?_⟩
  exact (error_ofSymmetric _ (symmetrize_isHermitian M) ha hab hband).trans
    ((frob_sub_comm _ _).le.trans (symmetrize_error M Q hQ))

end GMM.Whitening

end

/-! ## AnchorProbability -/
/-!
# Fresh uniform anchors for a random certified sample

The law of the ordered anchor tuple is uniform on all n^m tuples.
The certificate itself is not required to be measurable. It is enough to
have measurable fibres for the finite set of good anchors.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace GMM.Anchors
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n m : ℕ} [NeZero n]

/-- Uniform sampling with replacement. Sum over the tuples missing g. -/
theorem uniform_miss (b : Ω → Fin m → Fin n) (g : Finset (Fin n)) {a : ℝ}
    (hunif : ∀ u, P.real {ω | b ω = u} = 1 / (n : ℝ)^m)
    (hsize : a * n ≤ (g.card : ℝ)) :
    P.real {ω | ∀ j, b ω j ∉ g} ≤ Real.exp (m * (-a)) := by
  classical
  let F (u : {v : Fin m → Fin n // ∀ j, v j ∉ g}) := {ω | b ω = u.val}
  have hs : {ω | ∀ j, b ω j ∉ g} ⊆ ⋃ u, F u := by
    intro ω h
    exact Set.mem_iUnion.mpr ⟨⟨b ω, h⟩, rfl⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le F).trans ?_)
  calc
    _ = ∑ _u : {v : Fin m → Fin n // ∀ j, v j ∉ g}, 1 / (n : ℝ)^m :=
      Finset.sum_congr rfl fun u _ => hunif u.val
    _ = (((n - g.card : ℕ) : ℝ)^m / (n : ℝ)^m) := by
      rw [Finset.sum_const, Finset.card_univ, miss_count, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_div_assoc, mul_one]
    _ ≤ Real.exp (m * (-a)) := by
      have h := miss_bound g m (p := a) (by simpa using hsize)
      simpa only [Fintype.card_fin] using h

/-- Average over the measurable finite partition by the good anchor set.
Only independence of a fibre and the corresponding miss event is needed. -/
theorem random_set_miss (G : Ω → Finset (Fin n)) (b : Ω → Fin m → Fin n) (a : ℝ)
    (hsel : ∀ g, MeasurableSet {ω | G ω = g})
    (hind : ∀ g, IndepSet {ω | G ω = g} {ω | ∀ t, b ω t ∉ g} P)
    (hunif : ∀ u, P.real {ω | b ω = u} = 1 / (n : ℝ)^m) :
    P.real {ω | a * n ≤ ((G ω).card : ℝ) ∧ ∀ t, b ω t ∉ G ω} ≤
      Real.exp (m * (-a)) := by
  classical
  let A (g : Finset (Fin n)) := {ω | G ω = g}
  let M (g : Finset (Fin n)) := {ω | ∀ t, b ω t ∉ g}
  let E (g : Finset (Fin n)) := if a * n ≤ (g.card : ℝ) then A g ∩ M g else ∅
  have hs : {ω | a * n ≤ ((G ω).card : ℝ) ∧ ∀ t, b ω t ∉ G ω} ⊆ ⋃ g, E g := by
    intro ω hω
    obtain ⟨hsize, hmiss⟩ := hω
    refine Set.mem_iUnion.mpr ⟨G ω, ?_⟩
    unfold E
    rw [ite_eq_left hsize]
    exact ⟨rfl, hmiss⟩
  have hpart : (∑ g, P.real (A g)) = 1 := by
    have he : (⋃ g, A g) = Set.univ := by
      ext ω
      simp [A]
    have hpair : Pairwise (fun g f => Disjoint (A g) (A f)) := by
      intro g f hgf
      refine Set.disjoint_left.mpr ?_
      intro ω hg hf
      exact hgf ((show G ω = g from hg).symm.trans hf)
    have h : P (⋃ g, A g) = ∑' g, P (A g) := measure_iUnion hpair hsel
    rw [he, measure_univ, tsum_fintype] at h
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun g _ => measure_ne_top P (A g)), ← h, ENNReal.toReal_one]
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  calc
    _ ≤ ∑ g, P.real (A g) * Real.exp (m * (-a)) := by
      apply Finset.sum_le_sum
      intro g _
      unfold E
      split_ifs with h
      · have hi : P.real (A g ∩ M g) = P.real (A g) * P.real (M g) := by
          change (P ({ω | G ω = g} ∩ {ω | ∀ t, b ω t ∉ g})).toReal =
            (P {ω | G ω = g}).toReal * (P {ω | ∀ t, b ω t ∉ g}).toReal
          rw [(hind g).measure_inter_eq_mul, ENNReal.toReal_mul]
        rw [hi]
        exact mul_le_mul_of_nonneg_left (uniform_miss b g hunif h) ENNReal.toReal_nonneg
      · rw [measureReal_def, measure_empty, ENNReal.toReal_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    _ = Real.exp (m * (-a)) := by rw [← Finset.sum_mul, hpart, one_mul]

/-- The anchored reduction in Appendix D. The empirical certificate forces
at least three quarters of the retained inliers to be possible anchors. -/
theorem anchor_failure {ι : Type*} [Fintype ι] [Nonempty ι] {h : ℕ}
    (x : Ω → Fin n → V ι) (μ : V ι) (s : Ω → Finset (Fin n)) (b : Ω → Fin m → Fin n)
    {a B : ℝ} (hh : 0 < h) (hB : 0 < B)
    (hsel : ∀ g, MeasurableSet {ω | near (x ω) μ (s ω) B = g})
    (hind : ∀ g, IndepSet {ω | near (x ω) μ (s ω) B = g} {ω | ∀ t, b ω t ∉ g} P)
    (hunif : ∀ u, P.real {ω | b ω = u} = 1 / (n : ℝ)^m) :
    P.real {ω | (s ω).Nonempty ∧ 2 * a * n ≤ ((s ω).card : ℝ) ∧
      Certified (x ω) μ (s ω) B h ∧ ¬ ∃ j, b ω j ∈ near (x ω) μ (s ω) B} ≤
      Real.exp (m * (-a)) := by
  refine (measureReal_mono ?_).trans
    (random_set_miss (fun ω => near (x ω) μ (s ω) B) b a hsel hind hunif)
  rintro ω ⟨_, hsize, hc, hmiss⟩
  refine ⟨?_, fun j hj => hmiss ⟨j, hj⟩⟩
  have hc' : 3 * ((s ω).card : ℝ) ≤ 4 * ((near (x ω) μ (s ω) B).card : ℝ) := by
    exact_mod_cast hc.anchor_count hh hB
  change a * n ≤ ((near (x ω) μ (s ω) B).card : ℝ)
  linarith [Nat.cast_nonneg (α := ℝ) (s ω).card]

end GMM.Anchors

end

/-! ## MeasurableGaussian -/
/-!
# Measurable Gaussian and Hermite evaluations

A random output list needs only entrywise Borel measurability of its means and
whitening matrices. We work directly with matrix entries, without choosing a
measurable space on the type of invertible linear equivalences.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GMM.MeasurableGaussian

open SampleSplit

variable {Ω I J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- The determinant factor is measurable in the entries of the whitening map. -/
theorem jacobian (B : Ω → White ι)
    (hB : ∀ i k, Measurable (fun ω => LinearMap.toMatrix' (B ω).toLinearMap i k)) :
    Measurable (fun ω => AffineHermite.jacobian (B ω)) := by
  have hm : Measurable (fun ω i k => LinearMap.toMatrix' (B ω).toLinearMap i k) :=
    Measurable.of_eval fun i => Measurable.of_eval (hB i)
  have hmat : Continuous (fun M : ι → ι → ℝ => Matrix.of M) := by
    exact continuous_id
  have hc : Continuous (fun M : ι → ι → ℝ => |(Matrix.of M).det|) :=
    hmat.matrix_det.abs
  simp only [AffineHermite.jacobian, ← LinearMap.det_toMatrix']
  exact hc.measurable.comp hm

/-- Joint evaluation of a whitening map at a varying point and mean. -/
theorem whitened (B : Ω → White ι) (n x : Ω → ι → ℝ)
    (hB : ∀ i k, Measurable (fun ω => LinearMap.toMatrix' (B ω).toLinearMap i k))
    (hn : ∀ i, Measurable (fun ω => n ω i)) (hx : Measurable x) (i : ι) :
    Measurable (fun ω => B ω (x ω - n ω) i) := by
  have h (ω : Ω) : B ω (x ω - n ω) i =
      ∑ k, LinearMap.toMatrix' (B ω).toLinearMap i k * (x ω k - n ω k) := by
    change _ = (LinearMap.toMatrix' (B ω).toLinearMap).mulVec (x ω - n ω) i
    simp only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  simp_rw [h]
  apply Finset.measurable_fun_sum
  intro k _
  exact (hB i k).mul (((measurable_pi_apply k).comp hx).sub (hn k))

/-- Joint measurability of an actual full-covariance Gaussian density. -/
theorem gaussian (B : Ω → White ι) (n x : Ω → ι → ℝ)
    (hB : ∀ i k, Measurable (fun ω => LinearMap.toMatrix' (B ω).toLinearMap i k))
    (hn : ∀ i, Measurable (fun ω => n ω i)) (hx : Measurable x) :
    Measurable (fun ω => AffineHermite.gaussianDensity (B ω) (n ω) (x ω)) := by
  simp_rw [AffineHermite.gaussianDensity_formula]
  apply (jacobian B hB).mul
  apply Finset.measurable_fun_prod
  intro i _
  have hc : Continuous HermiteGaussian.phi :=
    continuous_iff_continuousAt.mpr fun y => (HermiteGaussian.hasDerivAt_phi y).continuousAt
  exact hc.measurable.comp (whitened B n x hB hn hx i)

/-- Joint measurability of an actual total-degree normalized Hermite feature. -/
theorem hermite (B : Ω → White ι) (n x : Ω → ι → ℝ)
    (hB : ∀ i k, Measurable (fun ω => LinearMap.toMatrix' (B ω).toLinearMap i k))
    (hn : ∀ i, Measurable (fun ω => n ω i)) (hx : Measurable x) (a : ι → ℕ) :
    Measurable (fun ω => TensorHermite.tensor a (AffineHermite.whitening (B ω) (n ω) (x ω))) := by
  simp only [TensorHermite.tensor, AffineHermite.whitening_apply]
  apply Finset.measurable_fun_prod
  intro i _
  exact (HermiteGaussian.normalizedHe (a i)).continuous.measurable.comp
    (whitened B n x hB hn hx i)

/-- Every fixed mixture is Borel. -/
theorem target [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (m : I → ι → ℝ) :
    Measurable (fun x => GaussianLearner.targetDensity w hw hsum A m x) := by
  change Measurable (fun x => ∑ i, w i * AffineHermite.gaussianDensity (A i) (m i) x)
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.mul (gaussian (fun _ => A i) (fun _ => m i) id
    (fun _ _ => measurable_const) (fun _ => measurable_const) measurable_id)

set_option maxHeartbeats 1200000 in
/-- Joint reference-density evaluations for a random first-stage list. -/
theorem list_reference (L : Ω → J → Reference ι)
    (hB : ∀ j i k, Measurable (fun ω => LinearMap.toMatrix' (L ω j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun ω => (L ω j).2 i)) (j : J) :
    Measurable (fun z : Ω × (ι → ℝ) =>
      AffineHermite.gaussianDensity (L z.1 j).1 (L z.1 j).2 z.2) :=
  gaussian (Ω := Ω × (ι → ℝ)) (ι := ι) (fun z => (L z.1 j).1) (fun z => (L z.1 j).2) Prod.snd
    (fun i k => (hB j i k).comp measurable_fst) (fun i => (hn j i).comp measurable_fst)
    measurable_snd

set_option maxHeartbeats 1200000 in
/-- Joint feature evaluations for a random first-stage list. -/
theorem list_feature (L : Ω → J → Reference ι)
    (hB : ∀ j i k, Measurable (fun ω => LinearMap.toMatrix' (L ω j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun ω => (L ω j).2 i))
    (D : ℕ) (j : J) (a : TensorHermite.Index ι D) :
    Measurable (fun z : Ω × (ι → ℝ) => TensorHermite.tensor (TensorHermite.degrees a)
      (AffineHermite.whitening (L z.1 j).1 (L z.1 j).2 z.2)) :=
  hermite (Ω := Ω × (ι → ℝ)) (ι := ι) (fun z => (L z.1 j).1) (fun z => (L z.1 j).2) Prod.snd
    (fun i k => (hB j i k).comp measurable_fst) (fun i => (hn j i).comp measurable_fst)
    measurable_snd (TensorHermite.degrees a)

end GMM.MeasurableGaussian

end

/-! ## IKReduction -/
/-!
# Appendix C from a strong-contamination decoder

The first stage sees a decoder seed and an unlabeled vector of observations.
The row of latent variables is used only to construct the coupling.
The decoder contract quantifies over every clean Gaussian and corruption
satisfying the budget, with no event involving the number of labels.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace GMM.IKReduction
open SampleSplit MainResults ListReduction

abbrev Row (I ι : Type*) := I × (I → ι → ℝ)
abbrev Batch (I ι : Type*) (m : ℕ) := Fin m → Row I ι
abbrev Decoder (Seed J ι : Type*) (m : ℕ) :=
  Seed → (Fin m → ι → ℝ) → J → Reference ι

variable {I ι J Seed Ω Ξ : Type*} {m s : ℕ}

def selectRow (r : Row I ι) : ι → ℝ := r.2 r.1

def observations (d : Batch I ι m) : Fin m → ι → ℝ :=
  fun j => selectRow (d j)

def componentRows (i : I) (d : Batch I ι m) : Fin m → ι → ℝ :=
  fun j => (d j).2 i

def lists (decode : Decoder Seed J ι m) (block : Fin s → Ω → Batch I ι m × Seed)
    (t : Fin s) (ω : Ω) : J → Reference ι :=
  decode (block t ω).2 (observations (block t ω).1)

variable [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] in
/-- Measurable local tests of independent blocks give independent events. -/
theorem independent_tests {D : Type*} [MeasurableSpace D] (b : Fin s → Ω → D)
    (hind : iIndepFun b P) {bad : Set D} (hbad : MeasurableSet bad) :
    iIndepSet (fun t => b t ⁻¹' bad) P := by
  have hi := hind.iIndep
  rw [iIndep_iff] at hi
  rw [iIndepSet_iff]
  intro S F hF
  apply hi
  intro t ht
  have hle : MeasurableSpace.generateFrom {b t ⁻¹' bad} ≤
      MeasurableSpace.comap (b t) (inferInstance : MeasurableSpace D) := by
    apply MeasurableSpace.generateFrom_le
    intro U hU
    rw [Set.mem_singleton_iff.mp hU]
    exact ⟨bad, hbad, rfl⟩
  exact hle _ (hF t ht)

variable [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Seed]

/-- Proposition C.2 as an external input. The corruption may depend on all
latent data but receives no decoder seed. No unknown Gaussian parameters
appear among the inputs of the decoder. -/
def Strong (P : Measure Ω) (ν : Measure Seed)
    (decode : Decoder Seed J ι m) (D : Type*) [MeasurableSpace D]
    (a Δ : ℝ) : Prop :=
  ∀ (W : White ι) (b : ι → ℝ) (data : Ω → D) (seed : Ω → Seed)
    (clean : D → Fin m → ι → ℝ),
    Measurable data → Measurable seed → Measurable clean →
    iIndepFun (fun j ω => clean (data ω) j) P →
    (∀ j, P.map (fun ω => clean (data ω) j) = (AffineHermite.gaussianDensity W b).toMeasure) →
    IndepFun data seed P → P.map seed = ν →
    ∀ y : D → Fin m → ι → ℝ, Measurable y →
      (∀ d, ((Finset.univ.filter fun j => y d j ≠ clean d j).card : ℝ) ≤ (1-a)*m) →
      P.real {ω | ¬∃ j, IK W b Δ (decode (seed ω) (y (data ω)) j)} ≤ 1/100

omit [Fintype ι] [DecidableEq ι] [Nonempty I] in
/-- Selecting a component by its discrete label is measurable. -/
theorem selectRow_measurable : Measurable (selectRow (I := I) (ι := ι)) := by
  intro S hS
  have heq : selectRow ⁻¹' S =
      ⋃ i : I, {r : Row I ι | r.1 = i} ∩ {r | r.2 i ∈ S} := by
    ext r
    simp [selectRow]
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  exact (measurable_fst (measurableSet_singleton i)).inter
    (((measurable_pi_apply i).comp measurable_snd) hS)

omit [DecidableEq ι] [Nonempty I] in
/-- The selected rows have the mixture law on every measurable set. -/
theorem selected_mass
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (r : Ω → Row I ι) (hr : Measurable r)
    (hlabels : ∀ i, P.real {ω | (r ω).1 = i} = w i)
    (hlaw : ∀ i, P.map (fun ω => (r ω).2 i) =
      (AffineHermite.gaussianDensity (A i) (μ i)).toMeasure)
    (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (hi : ∀ i, IndepSet {ω | (r ω).1 = i} {ω | (r ω).2 i ∈ S} P) :
    P.real {ω | selectRow (r ω) ∈ S} =
      (GaussianLearner.targetDensity w hw hsum A μ).toMeasure.real S := by
  have hdraw (i : I) : Measurable (fun ω => (r ω).2 i) :=
    (measurable_pi_apply i).comp hr.snd
  refine (observed_mass (fun ω => (r ω).1) (fun i ω => (r ω).2 i) w
    (fun i => hr.fst (measurableSet_singleton i)) hlabels S (fun i => hdraw i hS) hi).trans ?_
  rw [Proposal.density_real_apply _ hS]
  change _ = ∫ x in S, ∑ i, w i * AffineHermite.gaussianDensity (A i) (μ i) x
  rw [integral_finsetSum _ (fun i _ =>
    ((AffineHermite.gaussianDensity (A i) (μ i)).integrable.const_mul (w i)).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, ← Proposal.density_real_apply (AffineHermite.gaussianDensity (A i) (μ i)) hS, ← hlaw i,
    measureReal_def, measureReal_def, Measure.map_apply (hdraw i) hS]
  rfl

omit [Nonempty I] in
/-- The coupling and the black box imply the single-block input of
MainResults.general. The proof does not condition the unknown clean
data on successful decoding or a high inlier count. -/
theorem one_call (decode : Decoder Seed J ι m) (ν : Measure Seed)
    (D : Ω → Batch I ι m) (seed : Ω → Seed) (i : I) (W : White ι) (b : ι → ℝ)
    {a Δ : ℝ} (ha : a ≤ 1) (hstrong : Strong P ν decode (Batch I ι m) a Δ)
    (hrows : iIndepFun (fun j ω => D ω j) P)
    (hmeas : ∀ j, Measurable (fun ω => D ω j))
    (hlaw : ∀ j, P.map (fun ω => (D ω j).2 i) =
      (AffineHermite.gaussianDensity W b).toMeasure)
    (hms : Measurable seed) (hcoin : IndepFun D seed P) (hseed : P.map seed = ν) :
    P.real ({ω | ¬∃ j, IK W b Δ (decode (seed ω) (observations (D ω)) j)} ∩
      {ω | a*m ≤ count (fun j => {u | (D u j).1 = i}) ω}) ≤ 1/100 := by
  classical
  let valid : Set (Batch I ι m) :=
    {d | a*m ≤ ((Finset.univ.filter fun j => (d j).1 = i).card : ℝ)}
  have hclean : iIndepFun (fun j ω => componentRows i (D ω) j) P :=
    hrows.comp (fun _ r => r.2 i) (fun _ => (measurable_pi_apply i).comp measurable_snd)
  have hkeep (d : Batch I ι m) (hd : d ∈ valid) :
      ((Finset.univ.filter fun j => observations d j ≠ componentRows i d j).card : ℝ)
          ≤ (1-a)*m :=
    replacements_le (fun j => (d j).1) (fun j => (d j).2) i a hd
  have hmD : Measurable D := Measurable.of_eval hmeas
  have hmc : Measurable (componentRows (ι := ι) (m := m) i) :=
    Measurable.of_eval fun j => (measurable_pi_apply i).comp (measurable_pi_apply j).snd
  have hmo : Measurable (observations (I := I) (ι := ι) (m := m)) :=
    Measurable.of_eval fun j => selectRow_measurable.comp (measurable_pi_apply j)
  have hvalid : MeasurableSet valid := by
    let E (j : Fin m) := {d : Batch I ι m | (d j).1 = i}
    have he (j : Fin m) : MeasurableSet (E j) :=
      (measurable_pi_apply j).fst (measurableSet_singleton i)
    have hcnt : Measurable (count E) := by
      unfold count
      apply Finset.measurable_fun_sum
      intro j _
      exact measurable_const.indicator (he j)
    have heq : valid = {d | a*m ≤ count E d} := by
      ext d
      change _ ↔ a*m ≤ count E d
      rw [count_eq_card]
      rfl
    rw [heq]
    exact measurableSet_le measurable_const hcnt
  have ht := from_strong_contamination_for D (componentRows i) observations valid ((1-a)*m)
    (mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg _))
    (fun ω => decode (seed ω)) (IK W b Δ) hkeep
    Measurable (hmo.piecewise hvalid hmc)
    (hstrong W b D seed (componentRows i) hmD hms hmc hclean hlaw hcoin hseed)
  refine (measureReal_mono ?_).trans ht
  rintro ω ⟨hmiss,hcnt⟩
  refine ⟨hmiss,?_⟩
  change a*m ≤ count (fun j => {u | (D u j).1 = i}) ω at hcnt
  rw [count_eq_card] at hcnt
  exact hcnt

variable [Fintype J] [Nonempty J] [DecidableEq J]

/-- Two-stage learner from the external single-Gaussian decoder. Rows of
each block are independent. The blocks (with seeds) are independent.
Individual component draws may be correlated within a row, as long as
the labels select the required mixture and the clean marginal laws hold.
The first conclusion records that the data supplied to the decoder are
indeed i.i.d. mixture observations within each block. -/
theorem general [NeZero s] (hm : 0 < m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (wmin Δ ε δ : ℝ) (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i)
    (hΔ : 1 ≤ Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (decode : Decoder Seed J ι m) (ν : Measure Seed)
    (hstrong : Strong P ν decode (Batch I ι m) (wmin/2) Δ)
    (block : Fin s → Ω → Batch I ι m × Seed)
    (hblocks : iIndepFun block P)
    (hrows : ∀ t, iIndepFun (fun j ω => (block t ω).1 j) P)
    (hmeasRow : ∀ t j, Measurable (fun ω => (block t ω).1 j))
    (hprob : ∀ t j i, P.real {ω | ((block t ω).1 j).1 = i} = w i)
    (hlawRow : ∀ t j i, P.map (fun ω => ((block t ω).1 j).2 i) =
      (AffineHermite.gaussianDensity (A i) (μ i)).toMeasure)
    (hlabel : ∀ t j i (S : Set (ι → ℝ)), MeasurableSet S →
      IndepSet {ω | ((block t ω).1 j).1 = i} {ω | ((block t ω).1 j).2 i ∈ S} P)
    (hms : ∀ t, Measurable (fun ω => (block t ω).2))
    (hcoin : ∀ t, IndepFun (fun ω => (block t ω).1) (fun ω => (block t ω).2) P)
    (hseed : ∀ t, P.map (fun ω => (block t ω).2) = ν)
    (hbad : ∀ i, MeasurableSet {z : Batch I ι m × Seed |
      ¬∃ j, IK (A i) (μ i) Δ (decode z.2 (observations z.1) j)})
    (hmass : 2 * Real.log 200 / wmin^2 ≤ m)
    (hs : Real.log (Fintype.card I / (δ/2)) / Real.log 50 ≤ s)
    (X : Fin (GaussianLearner.sampleCount (J := Fin s × J) (ι := ι)
      (GaussianLearner.degree ε Δ) ε (δ/2)) → Ξ → ι → ℝ)
    (hind : iIndepFun X Q) (hmeas : ∀ i, AEMeasurable (X i) Q)
    (hlaw : ∀ i, Q.map (X i) = (GaussianLearner.targetDensity w hw hsum A μ).toMeasure)
    (hjoint : MeasurableSet (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (concatenate (lists decode block)) (GaussianLearner.degree ε Δ) ε hε hε1 X)) :
    (∀ t, iIndepFun (fun j ω => observations (block t ω).1 j) P ∧
      ∀ j (S : Set (ι → ℝ)), MeasurableSet S →
        P.real {ω | observations (block t ω).1 j ∈ S} =
          (GaussianLearner.targetDensity w hw hsum A μ).toMeasure.real S) ∧
    (P.prod Q).real (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (concatenate (lists decode block)) (GaussianLearner.degree ε Δ) ε hε hε1 X) ≤ δ := by
  classical
  constructor
  · intro t
    refine ⟨(hrows t).comp (fun _ => selectRow) (fun _ => selectRow_measurable), ?_⟩
    intro j S hS
    exact selected_mass w hw hsum A μ _ (hmeasRow t j) (hprob t j) (hlawRow t j)
      S hS (fun i => hlabel t j i S hS)
  let E (i : I) (t : Fin s) (j : Fin m) := {ω | ((block t ω).1 j).1 = i}
  have he (i : I) (t : Fin s) (j : Fin m) : MeasurableSet (E i t j) :=
    (hmeasRow t j).fst (measurableSet_singleton i)
  have hi (i : I) (t : Fin s) :
      iIndepFun (fun j => (E i t j).indicator (fun _ => (1:ℝ))) P := by
    let g : Row I ι → ℝ := fun r => ({i} : Set I).indicator (fun _ => (1:ℝ)) r.1
    have hg : Measurable g := (measurable_const.indicator (measurableSet_singleton i)).comp
      measurable_fst
    have heq : (fun j => (E i t j).indicator (fun _ => (1:ℝ))) =
        (fun j ω => g ((block t ω).1 j)) := by
      funext j ω
      by_cases h : ((block t ω).1 j).1 = i <;> simp [E, g, h]
    rw [heq]
    exact (hrows t).comp (fun _ => g) (fun _ => hg)
  have hle : wmin/2 ≤ 1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have hb := Finset.single_le_sum (s := Finset.univ) (f := w)
      (fun j _ => hw j) (Finset.mem_univ i)
    linarith [hlower i]
  exact MainResults.general hm w hw hsum A μ wmin Δ ε δ hmin hlower hΔ hε hε1 hδ
    (lists decode block) E he hi (fun i t j => hprob t j i) hmass
    (fun i t => one_call decode ν (fun ω => (block t ω).1) (fun ω => (block t ω).2)
      i (A i) (μ i) hle hstrong (hrows t) (hmeasRow t)
      (fun j => hlawRow t j i) (hms t) (hcoin t) (hseed t))
    (fun i => independent_tests block hblocks (hbad i)) hs X hind hmeas hlaw hjoint

end GMM.IKReduction

end

/-! ## MeasurableFit -/
/-!
# Joint measurability of the random-list empirical fit

All parameter vectors are handled in the ambient Euclidean space. Decoding is
only used at feasible points. Thus no regularity of an arbitrary extension
of the inverse outside the feasible set is needed.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace
set_option backward.isDefEq.respectTransparency false
namespace GMM.MeasurableFit

/-- The nearest point chosen in the definition of the optimizer is continuous. -/
theorem continuous_project {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Optimization.Domain E) : Continuous D.project := by
  suffices LipschitzWith 1 D.project from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hx := (norm_eq_iInf_iff_real_inner_le_zero D.convex (D.project_mem x)).mp
    (D.project_spec x).2 (D.project y) (D.project_mem y)
  have hy := (norm_eq_iInf_iff_real_inner_le_zero D.convex (D.project_mem y)).mp
    (D.project_spec y).2 (D.project x) (D.project_mem x)
  have h : ‖D.project x - D.project y‖ ^ 2 ≤
      ⟪x - y, D.project x - D.project y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right] at hx hy ⊢
    linarith
  have h' := h.trans (real_inner_le_norm _ _)
  by_contra! hlt
  have hm := mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt (norm_nonneg _) hlt)
  rw [sq] at h'
  exact hm.not_ge h'

variable {Z : Type*} [MeasurableSpace Z]

private theorem sum_real {α : Type*} (s : Finset α) (f : Z → α → ℝ)
    (h : ∀ a, Measurable (fun z => f z a)) :
    Measurable (fun z => ∑ a ∈ s, f z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact measurable_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private theorem sum_vector {α E : Type*} [NormedAddCommGroup E] (s : Finset α) (f : Z → α → E)
    (h : ∀ a, StronglyMeasurable (fun z => f z a)) :
    StronglyMeasurable (fun z => ∑ a ∈ s, f z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact stronglyMeasurable_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private theorem scale_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {v : Z → E} (h : StronglyMeasurable v) :
    StronglyMeasurable (fun z => c • v z) :=
  (show StronglyMeasurable (fun _ : Z => c) from stronglyMeasurable_const).smul h

private theorem sm_vector {α : Type*} [Fintype α] (v : Z → α → ℝ)
    (h : ∀ a, Measurable (fun z => v z a)) :
    StronglyMeasurable (fun z => (WithLp.toLp 2 (v z) : EuclideanSpace ℝ α)) := by
  have hm : Measurable v := Measurable.of_eval h
  have hc : Continuous (fun x : α → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ α)) :=
    by apply PiLp.continuous_toLp
  exact hc.comp_stronglyMeasurable hm.stronglyMeasurable

variable {X J N : Type*} [MeasurableSpace X] {μ : Measure X}
  [Fintype J] [Fintype N] [DecidableEq N] [Nonempty J] [Nonempty N]

/-- Entrywise information suffices to evaluate all three parts of a fitted density. -/
theorem measurable_model (R : Z → OrthonormalReferences μ J N)
    (x : Z → X) (A : Z → Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (hh : ∀ j, Measurable (fun z => (R z).reference j (x z)))
    (hv : ∀ j a, Measurable (fun z => (R z).feature j (x z) a))
    (hA : ∀ j a b, Measurable (fun z => (A z).block j a b)) :
    Measurable (fun z => (R z).fittedDensity (A z) γ hγ hγ' (x z)) := by
  simp only [OrthonormalReferences.fittedDensity_formula, PSD.background_eq,
    PSD.density, PSD.component, PSD.quadratic_eq_sum, PSD.referenceMixture,
    Matrix.trace, Matrix.diag_apply]
  refine Measurable.add (Measurable.add (measurable_const.mul ?_) (measurable_const.mul ?_))
    (measurable_const.mul (measurable_const.mul ?_))
  · refine sum_real _ _ (fun j => (hh j).mul ?_)
    refine sum_real _ _ (fun a => ?_)
    exact sum_real _ _ fun b => (hA j a b).mul ((hv j a).mul (hv j b))
  · refine sum_real _ _ (fun j => Measurable.mul ?_ (hh j))
    exact sum_real _ _ fun a => hA j a a
  · refine sum_real _ _ (fun j => (hh j).mul ?_)
    exact sum_real _ _ fun a => (hv j a).pow_const 2

/-- Measurability of one sample gradient, before the empirical average. -/
theorem sm_sample_gradient (R : Z → OrthonormalReferences μ J N)
    (x : Z → X) (A : Z → Feasible J N)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (hh : ∀ j, Measurable (fun z => (R z).reference j (x z)))
    (hv : ∀ j a, Measurable (fun z => (R z).feature j (x z) a))
    (hA : ∀ j a b, Measurable (fun z => (A z).block j a b)) :
    StronglyMeasurable (fun z => EmpiricalGradient.sampleGradient
      (R z) γ hγ hγ' (A z) (x z)) := by
  have hm := measurable_model R x A γ hγ hγ' hh hv hA
  simp only [EmpiricalGradient.sampleGradient, LossGeometry.coefficients,
    LossGeometry.quadraticCoefficients, LossGeometry.traceCoefficients]
  refine hm.inv.neg.stronglyMeasurable.smul ?_
  refine StronglyMeasurable.add (scale_vector (1-2*γ) ?_) (scale_vector γ ?_)
  · apply sm_vector
    intro t
    exact ((hh t.1).mul (hv t.1 t.2.1)).mul (hv t.1 t.2.2)
  · apply sm_vector
    intro t
    exact (hh t.1).mul measurable_const

omit [DecidableEq N] in
theorem decoded_entries (v : Z → EuclideanSpace ℝ (J × N × N))
    (hv : StronglyMeasurable v) (hk : ∀ z, v z ∈ ParameterDomain.carrier)
    (j : J) (a b : N) :
    Measurable (fun z => (ModelOptimization.decode (v z)).block j a b) := by
  have he : (fun z => (ModelOptimization.decode (v z)).block j a b) =
      (fun z => v z (j,a,b)) := by
    funext z
    exact congrArg (fun y : EuclideanSpace ℝ (J × N × N) => y (j,a,b))
      (ModelOptimization.parameter_decode (v z) (hk z))
  rw [he]
  have hc : Continuous (fun y : EuclideanSpace ℝ (J × N × N) => y (j,a,b)) :=
    PiLp.continuous_apply 2 _ (j,a,b)
  exact (hc.comp_stronglyMeasurable hv).measurable

/-- Joint measurability of the fitted entries for a varying reference family
and a varying finite training set. -/
theorem fit_entries {s : ℕ} (R : Z → OrthonormalReferences μ J N)
    (x : Z → Fin s → X) (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (hh : ∀ i j, Measurable (fun z => (R z).reference j (x z i)))
    (hv : ∀ i j a, Measurable (fun z => (R z).feature j (x z i) a))
    (T : ℕ) (hT : 0 < T) (j : J) (a b : N) :
    Measurable (fun z =>
      (ModelOptimization.fit (R z) γ hγ hγ' (x z) T).block j a b) := by
  let K := ParameterDomain.domain (J := J) (N := N)
  let g := fun z => ModelOptimization.ambientGradient (R z) γ hγ hγ' (x z)
  let η := ModelOptimization.stepSize (J := J) (N := N) γ T
  let u := ModelOptimization.initial (J := J) (N := N)
  have hu : u ∈ K.carrier := ParameterDomain.parameter_mem _
  have hm (t : ℕ) : StronglyMeasurable (fun z => K.iterate (g z) η u t) := by
    induction t with
    | zero => exact stronglyMeasurable_const
    | succ t ih =>
      have hd := decoded_entries (fun z => K.iterate (g z) η u t) ih
        (fun z => K.iterate_mem (g z) η u hu t)
      have hg : StronglyMeasurable (fun z => g z (K.iterate (g z) η u t)) := by
        simp only [g, ModelOptimization.ambientGradient, EmpiricalGradient.empiricalGradient]
        refine scale_vector (s:ℝ)⁻¹ ?_
        apply sum_vector
        intro i
        exact sm_sample_gradient R (fun z => x z i)
          (fun z => ModelOptimization.decode (K.iterate (g z) η u t))
          γ hγ hγ' (hh i) (hv i) hd
      have hstep : StronglyMeasurable (fun z =>
          K.iterate (g z) η u t - η • g z (K.iterate (g z) η u t)) :=
        ih.sub (scale_vector η hg)
      exact (continuous_project K).comp_stronglyMeasurable hstep
  have hav : StronglyMeasurable (fun z => K.average (g z) η u T) := by
    simp only [Optimization.Domain.average]
    refine scale_vector (T:ℝ)⁻¹ ?_
    apply sum_vector
    exact hm
  exact decoded_entries _ hav (fun z => K.average_mem (g z) η u hu T hT) j a b

/-- Joint evaluation at a fresh test point, with the prescribed smoothing. -/
theorem learned_measurable {s : ℕ} (R : Z → OrthonormalReferences μ J N)
    (x : Z → Fin s → X) (y : Z → X) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hh : ∀ i j, Measurable (fun z => (R z).reference j (x z i)))
    (hv : ∀ i j a, Measurable (fun z => (R z).feature j (x z i) a))
    (hh' : ∀ j, Measurable (fun z => (R z).reference j (y z)))
    (hv' : ∀ j a, Measurable (fun z => (R z).feature j (y z) a))
    (T : ℕ) (hT : 0 < T) :
    Measurable (fun z => Learner.learnedDensity (R z) ε hε hε1 (x z) T (y z)) := by
  let γ := Budget.gamma ε
  have hγ : 0 ≤ γ := (Budget.gamma_pos hε).le
  have hγ' : γ ≤ 1/2 := (Budget.gamma_le_quarter hε.le hε1).trans (by norm_num)
  exact measurable_model R y
    (fun z => ModelOptimization.fit (R z) γ hγ hγ' (x z) T) γ hγ hγ'
    hh' hv' (fit_entries R x γ hγ hγ' hh hv T hT)

/-- A measurable density family yields a measurable total variation statistic. -/
theorem measurable_tv [SFinite μ] (p : Density μ) (q : Z → Density μ)
    (hp : Measurable (fun x => p x))
    (hq : Measurable (fun z : Z × X => q z.1 z.2)) :
    Measurable (fun z => Distances.tv p (q z)) := by
  have hm : StronglyMeasurable (fun z : Z × X => |p z.2 - q z.1 z.2|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
      ((hp.comp measurable_snd).sub hq).norm.stronglyMeasurable
  have hi : StronglyMeasurable (fun z => ∫ x, |p x - q z x| ∂μ) := by
    exact hm.integral_prod_right' (ν := μ)
  exact hi.measurable.div measurable_const

private theorem two_stage {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [SFinite μ] (p : Density μ) (R : Ω → OrthonormalReferences μ J N)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : ℕ} (F : Fin s → Ξ → X) (T : ℕ) (hT : 0 < T)
    (hp : Measurable (fun x => p x)) (hF : ∀ i, Measurable (F i))
    (href : ∀ j, Measurable (fun z : Ω × X => (R z.1).reference j z.2))
    (hfeat : ∀ j a, Measurable (fun z : Ω × X => (R z.1).feature j z.2 a)) :
    MeasurableSet {z : Ω × Ξ | ε < Distances.tv p
      (Learner.learnedDensity (R z.1) ε hε hε1 (fun i => F i z.2) T)} := by
  let q := fun z : Ω × Ξ => Learner.learnedDensity (R z.1) ε hε hε1 (fun i => F i z.2) T
  have ht (i : Fin s) :
      Measurable (fun z : (Ω × Ξ) × X => (z.1.1, F i z.1.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((hF i).comp (measurable_snd.comp measurable_fst))
  have hy : Measurable (fun z : (Ω × Ξ) × X => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hq : Measurable (fun z : (Ω × Ξ) × X => q z.1 z.2) := by
    refine learned_measurable (Z := (Ω × Ξ) × X) (μ := μ) (J := J) (N := N)
      (fun z => R z.1.1) (fun z i => F i z.1.2) Prod.snd ε hε hε1
      ?_ ?_ ?_ ?_ T hT
    · exact fun i j => (href j).comp (ht i)
    · exact fun i j a => (hfeat j a).comp (ht i)
    · exact fun j => (href j).comp hy
    · exact fun j a => (hfeat j a).comp hy
  exact measurableSet_lt measurable_const (measurable_tv p q hp hq)

section SampleSplit
open SampleSplit

variable {Ω Ξ I ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [Fintype I] [Fintype ι] [DecidableEq ι] [DecidableEq J]

omit [DecidableEq ι] [DecidableEq J] in
set_option maxHeartbeats 1800000 in
/-- All randomness of the learned density can be handled jointly. Test
points and the second batch are pulled back through different projections. -/
theorem failureEvent_measurable
    (p : Density (volume : Measure (ι → ℝ))) (L : Ω → J → Reference ι)
    (D : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : ℕ} (X : Fin s → Ξ → ι → ℝ)
    (hp : Measurable (fun x => p x)) (hX : ∀ i, Measurable (X i))
    (href : ∀ j, Measurable (fun z : Ω × (ι → ℝ) =>
      AffineHermite.gaussianDensity (L z.1 j).1 (L z.1 j).2 z.2))
    (hfeat : ∀ j (a : TensorHermite.Index ι D), Measurable (fun z : Ω × (ι → ℝ) =>
      TensorHermite.tensor (TensorHermite.degrees a)
        (AffineHermite.whitening (L z.1 j).1 (L z.1 j).2 z.2))) :
    MeasurableSet (failureEvent p L D ε hε hε1 X) := by
  unfold failureEvent run GaussianLearner.learnedDensity
  refine two_stage (Ω := Ω) (Ξ := Ξ) (X := ι → ℝ) (μ := volume)
    (J := J) (N := TensorHermite.Index ι D) p
    (fun ω => AffineHermite.references (ι := ι) J D
      (fun j => (L ω j).1) (fun j => (L ω j).2))
    ε hε hε1 X (GaussianLearner.iterationCount (J := J) (ι := ι) D ε)
    (GaussianLearner.iterationCount_pos (J := J) (ι := ι) D ε) hp hX ?_ ?_
  · exact href
  · exact hfeat

omit [DecidableEq J] in
set_option maxHeartbeats 1200000 in
/-- The only random inputs needed here are measurable reference entries,
measurable means, and the measurable observations used for fitting. -/
theorem gaussian_failureEvent_measurable
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (m : I → ι → ℝ) (L : Ω → J → Reference ι)
    (D : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : ℕ} (X : Fin s → Ξ → ι → ℝ)
    (hB : ∀ j i k, Measurable (fun ω =>
      LinearMap.toMatrix' (L ω j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun ω => (L ω j).2 i))
    (hX : ∀ i, Measurable (X i)) :
    MeasurableSet (failureEvent (GaussianLearner.targetDensity w hw hsum A m)
      L D ε hε hε1 X) := by
  exact failureEvent_measurable _ L D ε hε hε1 X
    (MeasurableGaussian.target w hw hsum A m) hX
    (MeasurableGaussian.list_reference L hB hn)
    (MeasurableGaussian.list_feature L hB hn D)

end SampleSplit
end GMM.MeasurableFit

end

/-! ## WarmStart -/
/-!
# Converting decoder outputs to one shared random reference list

All calls read only observations and random indices. The hidden component,
subset and matching appear in proofs. Repeating the entire Cartesian product
once per block keeps the dependence on the number of blocks linear.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace GMM.WarmStart
open SampleSplit MainResults WellConditioned Anchors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {m n h : ℕ}

/-- Each decoder gives a fixed ordered array of candidates. Positions beyond
the output length may return zero or repeat another point. -/
abbrev Decoder (n : ℕ) (ι : Type*) :=
  (Fin n → V ι) → Finset (Fin n) → ℝ → ℝ → ℕ → V ι

def outputs (f : Decoder n ι) (z : Fin n → V ι) (s : Finset (Fin n))
    (a R : ℝ) : Finset (V ι) := by
  classical
  exact (Finset.range (Nat.floor (4/a))).image (f z s a R)

omit [Nonempty ι] [DecidableEq ι] in
theorem output_has_index {f : Decoder n ι} {z : Fin n → V ι}
    {s : Finset (Fin n)} {a R : ℝ} {u : V ι} (hu : u ∈ outputs f z s a R) :
    ∃ j : Fin (Nat.floor (4/a)), f z s a R j.val = u := by
  classical
  obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp hu
  exact ⟨⟨j,Finset.mem_range.mp hj⟩,hv⟩

def vec (Q : Matrix ι ι ℝ) : V (ι × ι) :=
  WithLp.toLp 2 fun t : ι × ι => Q t.1 t.2

def unvec (v : V (ι × ι)) : Matrix ι ι ℝ := Matrix.of fun i j => v (i,j)

omit [Nonempty ι] [DecidableEq ι] in
theorem unvec_error (v : V (ι × ι)) (Q : Matrix ι ι ℝ) :
    WellConditioned.frobSq (unvec v - Q) = ‖v - vec Q‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
    vec, unvec, WellConditioned.frobSq]

omit [Nonempty ι] in
theorem cov_symm (A : White ι) : (covariance A).IsHermitian := by
  show (covariance A).conjTranspose = covariance A
  ext i j
  simp only [WellConditioned.covariance, RelativeGaussian.relativeCovariance, Matrix.conjTranspose_apply,
    star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

structure Settings (n m h : ℕ) (ι : Type*) [Fintype ι] where
  means : Decoder n ι
  matrices : Decoder n (ι × ι)
  a : ℝ
  c : ℝ
  B : ℝ
  D : ℝ
  R : ℝ
  K : ℝ
  α : ℝ
  β : ℝ
  H : ℝ
  ha : 0 < a
  ha1 : a ≤ 1
  hc : 0 < c
  hc1 : c ≤ 1
  hB : 0 < B
  hD : 0 < D
  hR : 0 ≤ R
  hK : 0 ≤ K
  hα : 0 < α
  hβ : α ≤ β
  hH : 1 ≤ H
  hh : 0 < h
  hlogA : Real.log (1/a) ≤ h
  hlogC : Real.log (1/c) ≤ h
  meanScale : (2*B*K*Real.exp 1)^2 ≤ β*H
  covScale : (D*K*Real.exp 1)^2 ≤ β^2*H^2
  meanKS : ListGuarantee (outputs means) h K
  matrixKS : ListGuarantee (outputs matrices) h K

structure Batch (n m : ℕ) (ι : Type*) where
  x : Fin n → V ι
  first : Fin n → V ι
  second : Fin n → V ι
  draw : Fin m → Fin n

def lifted (y : Batch n m ι) (l : Fin n) : V (ι × ι) :=
  liftCov (pair (y.first l) (y.second l))

variable (r : Settings n m h ι)

def meanSize : ℕ := Nat.ceil ((m:ℝ) * (4/r.a)) + 1
def covSize : ℕ := Nat.ceil (4/r.c) + 1
abbrev Slots := Fin (meanSize r) × Fin (covSize r)

instance : Nonempty (Slots r) := by
  unfold Slots meanSize covSize
  infer_instance

abbrev MeanIndex := Fin m × Fin (Nat.floor (4/r.a))

def index (j : Fin (meanSize r)) : Option (MeanIndex r) :=
  if hj : j.val < m * Nat.floor (4/r.a) then some (finProdFinEquiv.symm ⟨j.val,hj⟩)
  else none

omit [Nonempty ι] [DecidableEq ι] in
theorem index_surj (u : MeanIndex r) : ∃ j, index r j = some u := by
  have h : m * Nat.floor (4/r.a) ≤ Nat.ceil ((m:ℝ)*(4/r.a)) := by
    have ha := r.ha
    have hf : ((Nat.floor (4/r.a)) : ℝ) ≤ 4/r.a := Nat.floor_le (by positivity)
    exact_mod_cast (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg m)).trans (Nat.le_ceil _)
  let j := finProdFinEquiv u
  refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (h.trans (Nat.le_succ _))⟩, ?_⟩
  simp only [index,dite_eq_left j.isLt,Fin.eta]
  exact congrArg some (finProdFinEquiv.symm_apply_apply u)

def perAnchor (y : Batch n m ι) (t : Fin m) (j : ℕ) : V ι :=
  let a := y.x (y.draw t)
  restore a (2*r.B) (r.means (standardize a (2*r.B) ∘ y.x)
    (retained y.x a r.B) r.a (Real.sqrt (Fintype.card ι)) j)

def meanCandidate (y : Batch n m ι) (j : Fin (meanSize r)) : ι → ℝ :=
  match index r j with
  | none => 0
  | some (t,k) => fun i => (perAnchor r y t k.val) i

def rawCov (y : Batch n m ι) (j : Fin (covSize r)) : V (ι × ι) :=
  restore 0 r.D (r.matrices (standardize 0 r.D ∘ lifted y) Finset.univ r.c r.R j.val)

def covCandidate (y : Batch n m ι) (j : Fin (covSize r)) : White ι :=
  Whitening.fromMatrix (unvec (rawCov r y j)) r.hα r.hβ

def block (y : Batch n m ι) (j : Slots r) : Reference ι :=
  (covCandidate r y j.2, meanCandidate r y j.1)

def good (A : White ι) (μ : ι → ℝ) (c : Reference ι) : Prop :=
  meanOK μ r.β r.H c.2 ∧ covOK A r.α r.β r.H c.1

def valid (x : Fin n → V ι) (u : V ι) (s : Finset (Fin n)) (B f : ℝ) (h : ℕ) : Prop :=
  s.Nonempty ∧ f * n ≤ (s.card : ℝ) ∧ Certified x u s B h

omit [DecidableEq ι] in
theorem mean_hit (y : Batch n m ι) (μ : ι → ℝ) (s : Finset (Fin n))
    (hs : valid y.x (WithLp.toLp 2 μ) s r.B (2*r.a) h)
    (hd : ∃ t, y.draw t ∈ near y.x (WithLp.toLp 2 μ) s r.B) :
    ∃ j, meanOK μ r.β r.H (meanCandidate r y j) := by
  obtain ⟨t,ht⟩ := hd
  obtain ⟨u,hu,he⟩ := anchor_decode r.meanKS r.hK hs.2.2 hs.1 r.hh r.hB r.ha r.ha1
    r.hlogA (by simpa only [Fintype.card_fin] using hs.2.1) (y.x (y.draw t))
    (Finset.mem_filter.mp ht).2
  obtain ⟨k,hk⟩ := output_has_index hu
  obtain ⟨j,hj⟩ := index_surj r (t,k)
  refine ⟨j, ?_⟩
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans r.meanScale
  rw [norm_sub_rev, EuclideanSpace.real_norm_sq_eq] at hsq
  simpa [meanOK, meanCandidate, hj, perAnchor, hk] using hsq

omit [Nonempty ι] in
theorem cov_hit (y : Batch n m ι) (A : White ι) (s : Finset (Fin n))
    (hband : InBand (covariance A) r.α r.β)
    (hr : ‖vec (covariance A)‖ ≤ r.D * r.R)
    (hs : valid (lifted y) (vec (covariance A)) s r.D r.c h) :
    ∃ j, covOK A r.α r.β r.H (covCandidate r y j) := by
  obtain ⟨u,hu,he⟩ := bounded_decode r.matrixKS r.hK hs.2.2 hs.1 r.hh r.hD r.hc
    r.hc1 r.hlogC (by simpa only [Fintype.card_fin] using hs.2.1) r.R r.hR hr
  obtain ⟨j,hj⟩ := output_has_index hu
  have hlt : j.val < covSize r := by
    have hc := r.hc
    have hb : Nat.floor (4/r.c) ≤ Nat.ceil (4/r.c) := by
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ 4/r.c)).trans (Nat.le_ceil _)
    exact lt_of_lt_of_le j.isLt (hb.trans (Nat.le_succ _))
  refine ⟨⟨j.val,hlt⟩, ?_⟩
  simp only [covCandidate, rawCov, hj]
  have hw := Whitening.fromMatrix_spec (unvec (restore 0 r.D u)) (covariance A)
    r.hα r.hβ (cov_symm A) hband
  rw [unvec_error] at hw
  exact ⟨hw.1,hw.2.trans ((pow_le_pow_left₀ (norm_nonneg _) he 2).trans r.covScale)⟩

variable {Ω Ξ I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def missedAnchor (y : Batch n m ι) (μ : ι → ℝ) (s : Finset (Fin n)) : Prop :=
  valid y.x (WithLp.toLp 2 μ) s r.B (2*r.a) h ∧
    ¬ ∃ t, y.draw t ∈ near y.x (WithLp.toLp 2 μ) s r.B

/-- A single block fails only if too few inliers or a certificate failure
invalidates a decoder input, or if the random anchor search fails. -/
theorem one_block (Y : Ω → Batch n m ι) (A : White ι) (μ : ι → ℝ)
    (s t : Ω → Finset (Fin n)) (hband : InBand (covariance A) r.α r.β)
    (hr : ‖vec (covariance A)‖ ≤ r.D * r.R)
    (hs : P.real {ω | ¬valid (Y ω).x (WithLp.toLp 2 μ) (s ω) r.B (2*r.a) h} ≤ 1/200)
    (ht : P.real {ω | ¬valid (lifted (Y ω)) (vec (covariance A)) (t ω) r.D r.c h} ≤ 1/200)
    (ha : P.real {ω | missedAnchor r (Y ω) μ (s ω)} ≤ 1/100) :
    P.real {ω | ¬∃ j, good r A μ (block r (Y ω) j)} ≤ 1/50 := by
  let F := {ω | ¬valid (Y ω).x (WithLp.toLp 2 μ) (s ω) r.B (2*r.a) h}
  let G := {ω | ¬valid (lifted (Y ω)) (vec (covariance A)) (t ω) r.D r.c h}
  let E := {ω | missedAnchor r (Y ω) μ (s ω)}
  have hsub : {ω | ¬∃ j, good r A μ (block r (Y ω) j)} ⊆ (F ∪ G) ∪ E := by
    intro ω hm
    by_contra hout
    have hf : ω ∉ F := fun he => hout (Or.inl (Or.inl he))
    have hg : ω ∉ G := fun he => hout (Or.inl (Or.inr he))
    have h1 : valid (Y ω).x (WithLp.toLp 2 μ) (s ω) r.B (2*r.a) h := not_not.mp hf
    have h2 : valid (lifted (Y ω)) (vec (covariance A)) (t ω) r.D r.c h := not_not.mp hg
    have hanchor : ∃ j, (Y ω).draw j ∈ near (Y ω).x (WithLp.toLp 2 μ) (s ω) r.B :=
      Classical.byContradiction fun hna => hout (Or.inr ⟨h1,hna⟩)
    obtain ⟨j,hj⟩ := mean_hit r (Y ω) μ (s ω) h1 hanchor
    obtain ⟨k,hk⟩ := cov_hit r (Y ω) A (t ω) hband hr h2
    exact hm ⟨(j,k),hj,hk⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  exact (add_le_add ((measureReal_union_le F G).trans (add_le_add hs ht)) ha).trans
    (by norm_num)

omit [DecidableEq ι] in
/-- The anchor term has no decoder-success premise. A random draw independent
of the finite set of near inliers suffices, including for a random input batch. -/
theorem anchor_term [NeZero n] (Y : Ω → Batch n m ι) (μ : ι → ℝ)
    (s : Ω → Finset (Fin n))
    (hsel : ∀ g, MeasurableSet {ω | near (Y ω).x (WithLp.toLp 2 μ) (s ω) r.B = g})
    (hind : ∀ g, IndepSet {ω | near (Y ω).x (WithLp.toLp 2 μ) (s ω) r.B = g}
      {ω | ∀ j, (Y ω).draw j ∉ g} P)
    (hunif : ∀ u, P.real {ω | (Y ω).draw = u} = 1 / (n:ℝ)^m)
    (hlen : Real.log 100 ≤ m * r.a) :
    P.real {ω | missedAnchor r (Y ω) μ (s ω)} ≤ 1/100 := by
  have hbound := Anchors.anchor_failure (P := P) (a := r.a)
    (fun ω => (Y ω).x) (WithLp.toLp 2 μ) s (fun ω => (Y ω).draw) r.hh r.hB hsel hind hunif
  have hsub : {ω | missedAnchor r (Y ω) μ (s ω)} ⊆
      {ω | (s ω).Nonempty ∧ 2 * r.a * n ≤ ((s ω).card : ℝ) ∧
       Certified (Y ω).x (WithLp.toLp 2 μ) (s ω) r.B h ∧
       ¬ ∃ j, (Y ω).draw j ∈ near (Y ω).x (WithLp.toLp 2 μ) (s ω) r.B} := by
    rintro ω ⟨⟨hne,hsize,hcert⟩,hmiss⟩
    exact ⟨hne,hsize,hcert,hmiss⟩
  refine (measureReal_mono hsub).trans (hbound.trans ?_)
  calc
    _ ≤ Real.exp (-Real.log 100) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 100), one_div]

variable [Fintype I] [Nonempty I] {l : ℕ} [NeZero l]

def references (Y : Fin l → Ω → Batch n m ι) : Ω → Fin l × Slots r → Reference ι :=
  fun ω z => block r (Y z.1 ω) z.2

/-- Appendix D and the PSD stage. The data hypotheses bound the probability of
an invalid *empirical input* to KS. They do not assume the existence of a good
estimated list. All pairs from one block are used before concatenating blocks. -/
theorem fit
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (Y : Fin l → Ω → Batch n m ι)
    (s t : I → Fin l → Ω → Finset (Fin n))
    (hband : ∀ i, InBand (covariance (A i)) r.α r.β)
    (hr : ∀ i, ‖vec (covariance (A i))‖ ≤ r.D * r.R)
    (hs : ∀ i b, P.real {ω | ¬valid (Y b ω).x (WithLp.toLp 2 (μ i))
      (s i b ω) r.B (2*r.a) h} ≤ 1/200)
    (ht : ∀ i b, P.real {ω | ¬valid (lifted (Y b ω)) (vec (covariance (A i)))
      (t i b ω) r.D r.c h} ≤ 1/200)
    (ha : ∀ i b, P.real {ω | missedAnchor r (Y b ω) (μ i) (s i b ω)} ≤ 1/100)
    (hindBlocks : ∀ i, iIndepSet
      (fun b => {ω | ¬∃ j, good r (A i) (μ i) (block r (Y b ω) j)}) P)
    (hl : Real.log (Fintype.card I / (δ/2)) / Real.log 50 ≤ l)
    (X : Fin (GaussianLearner.sampleCount (J := Fin l × Slots r) (ι := ι)
      (WellConditioned.degree ε (r.β/r.α) r.H) ε (δ/2)) → Ξ → ι → ℝ)
    (hind : iIndepFun X Q) (hmeas : ∀ i, AEMeasurable (X i) Q)
    (hlaw : ∀ i, Q.map (X i) = (GaussianLearner.targetDensity w hw hsum A μ).toMeasure)
    (hjoint : MeasurableSet (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (references r Y) (WellConditioned.degree ε (r.β/r.α) r.H) ε hε hε1 X)) :
    (P.prod Q).real (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (references r Y) (WellConditioned.degree ε (r.β/r.α) r.H) ε hε hε1 X) ≤ δ := by
  have hp : 0 < δ/2 := by positivity
  have hκ : 1 ≤ r.β/r.α := (le_div_iff₀ r.hα).mpr (by simpa using r.hβ)
  have hall := ListReduction.amplify (P := P) (fun b ω => block r (Y b ω))
    (fun i => good r (A i) (μ i)) hindBlocks
    (fun i b => one_block r (Y b) (A i) (μ i) (s i b) (t i b) (hband i) (hr i)
      (hs i b) (ht i b) (ha i b)) hp hl
  refine le_trans (from_lists (P := P) (Q := Q) (references r Y)
    (fun i => good r (A i) (μ i)) _ hjoint hp.le hp.le hall ?_) (by linarith)
  intro ω f hf
  exact WellConditioned.fit_tv_failure_default w hw hsum A μ
    (fun j => (references r Y ω j).1) (fun j => (references r Y ω j).2) f
    (r.β/r.α) r.H hκ r.hH (fun i =>
      coverage_of_physical _ _ _ _ r.hα r.hβ (hband i) (hf i).2.1 (hf i).2.2 (hf i).1)
    ε hε hε1 (δ/2) hp X hind hmeas hlaw

end GMM.WarmStart

end

/-! ## InlierCertificate -/
/-!
# Random inliers and the moment certificate

We use the clean-row coupling. The random mask is independent of a clean
experiment Z. The learner reads only the observed rows, which agree with the
clean rows on the retained positions. The mask may select any subset.
No measurability assertion about membership in the SOS cone is needed.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace GMM.WarmStart
open Anchors

variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [Fintype ι] {n h : ℕ}

omit [IsProbabilityMeasure Q] in
/-- Conditioning on a finite label mask. We cover each arbitrary exceptional
set by a measurable hull *in the clean experiment*, before composing with Z. -/
theorem finite_mask {F : Type*} [Fintype F]
    (S : Ω → F) (Z : Ω → Ξ) (hZ : MeasurePreserving Z P Q)
    (hs : ∀ s, MeasurableSet {ω | S ω = s})
    (hi : ∀ s T, MeasurableSet T → IndepSet {ω | S ω = s} (Z ⁻¹' T) P)
    (bad : F → Set Ξ) {p : ℝ} (hb : ∀ s, Q.real (bad s) ≤ p) :
    P.real {ω | Z ω ∈ bad (S ω)} ≤ p := by
  classical
  let A (s : F) := {ω | S ω = s}
  let C (s : F) := toMeasurable Q (bad s)
  have hc (s : F) : MeasurableSet (C s) := measurableSet_toMeasurable Q _
  have hsub : {ω | Z ω ∈ bad (S ω)} ⊆ ⋃ s, (A s ∩ (Z ⁻¹' C s)) := by
    intro ω hw
    exact Set.mem_iUnion.mpr ⟨S ω, rfl, subset_toMeasurable Q _ hw⟩
  have hsum : ∑ s, P.real (A s) = 1 := by
    have he : (⋃ s, A s) = Set.univ := by ext ω; simp [A]
    have hd : Pairwise (fun s t => Disjoint (A s) (A t)) := by
      intro s t hst
      exact Set.disjoint_left.mpr fun ω h1 h2 =>
        hst ((show S ω = s from h1).symm.trans h2)
    have hm : P (⋃ s, A s) = ∑' s, P (A s) := measure_iUnion hd hs
    rw [he, measure_univ, tsum_fintype] at hm
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun s _ => measure_ne_top P (A s))]
    exact (congrArg ENNReal.toReal hm.symm).trans ENNReal.toReal_one
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ s, P.real (A s) * p := by
      refine Finset.sum_le_sum fun s _ => ?_
      have he : P (A s ∩ Z ⁻¹' C s) = P (A s) * P (Z ⁻¹' C s) :=
        (hi s (C s) (hc s)).measure_inter_eq_mul
      rw [measureReal_def, he, hZ.measure_preimage (hc s).nullMeasurableSet,
        ENNReal.toReal_mul, show Q (C s) = Q (bad s) from measure_toMeasurable (bad s)]
      exact mul_le_mul_of_nonneg_left (hb s) ENNReal.toReal_nonneg
    _ = p := by rw [← Finset.sum_mul, hsum, one_mul]

theorem agree_cert {x y : Fin n → V ι} {μ : V ι} {s : Finset (Fin n)} {B : ℝ}
    (hxy : ∀ a ∈ s, x a = y a) (hy : Certified y μ s B h) :
    Certified x μ s B h := by
  have he : Anchors.moment x μ s h = Anchors.moment y μ s h := by
    unfold Anchors.moment
    exact Finset.sum_congr rfl fun a ha => by rw [hxy a ha]
  unfold Certified
  rw [he]
  exact hy

/-- The input required by both KS calls. For means one takes f = wmin / 2.
For the paired covariance rows one takes f = wmin² / 2. The law of the clean
rows enters only through the moment and independence hypotheses below. -/
theorem valid_failure
    (x : Ω → Fin n → V ι) (μ : V ι) (S : Ω → Finset (Fin n))
    (Z : Ω → Ξ) (hZ : MeasurePreserving Z P Q)
    (X : Fin n → Ξ → V ι) (hmatch : ∀ ω a, a ∈ S ω → x ω a = X a (Z ω))
    (hS : ∀ s, MeasurableSet {ω | S ω = s})
    (hindS : ∀ s T, MeasurableSet T → IndepSet {ω | S ω = s} (Z ⁻¹' T) P)
    (G : (Fin h → ι) → (Fin h → ι) → ℝ)
    {b B M t f : ℝ} (hf : 0 < f) (hn : 0 < n) (ht : 0 < t) (hM : 0 ≤ M)
    (hpop : SOS (MvPolynomial.C b * radiusPoly ι ^ h - gramForm (tensorPoly ι h) G))
    (hbudget : b + t ≤ B ^ (2*h))
    (hmeas : ∀ a, Measurable (X a))
    (hind : ∀ a c, a ≠ c → IndepFun (X a) (X c) Q)
    (hraw : ∀ a, Integrable (fun ξ => ‖X a ξ - μ‖ ^ (4*h)) Q)
    (hmoment : ∀ a, (∫ ξ, ‖X a ξ - μ‖ ^ (4*h) ∂Q) ≤ M)
    (hmean : ∀ a i j, (∫ ξ, outerTensor (X a ξ - μ) h i j ∂Q) = G i j)
    (hsize : M / (f * n) / t^2 ≤ 1/400)
    (hcount : P.real {ω | ((S ω).card : ℝ) < f * n} ≤ 1/400) :
    P.real {ω | ¬valid (x ω) μ (S ω) B f h} ≤ 1/200 := by
  let bad (s : Finset (Fin n)) : Set Ξ :=
    {ξ | f * n ≤ (s.card : ℝ) ∧ ¬ Certified (fun a => X a ξ) μ s B h}
  have hp : 0 < f * n := by positivity
  have pos (s : Finset (Fin n)) (hs : f * n ≤ (s.card : ℝ)) : s.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast hp.trans_le hs
  have hb (s : Finset (Fin n)) : Q.real (bad s) ≤ 1/400 := by
    by_cases hs : f * n ≤ (s.card : ℝ)
    · have he := independent_empirical_certificate_failure X μ s (pos s hs) h G
        ht hpop hbudget hmeas hind hraw hmoment hmean
      refine (measureReal_mono (show bad s ⊆
        {ξ | ¬ Certified (fun a => X a ξ) μ s B h} from fun _ hξ => hξ.2)).trans
        (he.trans (le_trans ?_ hsize))
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hM hp hs) (sq_nonneg t)
    · have he : bad s = ∅ := by ext; simp [bad,hs]
      rw [he, measureReal_def, measure_empty, ENNReal.toReal_zero]
      norm_num
  have hsub : {ω | ¬valid (x ω) μ (S ω) B f h} ⊆
      {ω | ((S ω).card : ℝ) < f * n} ∪ {ω | Z ω ∈ bad (S ω)} := by
    intro ω hbad
    rcases lt_or_ge ((S ω).card : ℝ) (f*n) with hlt | hs
    · exact Or.inl hlt
    · exact Or.inr ⟨hs, fun hcert => hbad ⟨pos _ hs, hs, agree_cert (hmatch ω) hcert⟩⟩
  have he := finite_mask S Z hZ hS hindS bad hb
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hcount he).trans (by norm_num)))

/-- Instantiate the count term with independent component indicators.
Paired rows use the intersection of the two independent label events. -/
theorem count_failure (S : Ω → Finset (Fin n)) (hn : 0 < n)
    (E : Fin n → Set Ω) (hmask : ∀ ω a, a ∈ S ω ↔ ω ∈ E a)
    (hmeas : ∀ j, MeasurableSet (E j))
    (hind : iIndepFun (fun j => (E j).indicator (fun _ => (1:ℝ))) P)
    {f : ℝ} (hf : 0 < f) (hlaw : ∀ j, 2*f ≤ P.real (E j))
    (hsize : 2 * Real.log 800 / (2*f)^2 ≤ n) :
    P.real {ω | ((S ω).card : ℝ) < f * n} ≤ 1/400 := by
  classical
  have he (ω : Ω) : ListReduction.count E ω = ((S ω).card : ℝ) := by
    have h : Finset.univ.filter (fun j => ω ∈ E j) = S ω := by
      ext j
      simp [hmask]
    rw [ListReduction.count_eq_card, h]
  have ht := ListReduction.count_below_half hn E hmeas hind (by positivity : 0 < 2*f) hlaw
  simp_rw [he, show 2*f/2 = f by ring] at ht
  apply ht.trans
  have hb := (div_le_iff₀ (by positivity : 0 < (2*f)^2)).mp hsize
  calc
    _ ≤ 2 * Real.exp (-Real.log 800) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 800)]; norm_num

end GMM.WarmStart

end

/-! ## Radius -/
/-!
# A public radius for the covariance decoder in Appendix D

A symmetric covariance in the prescribed spectral interval has Frobenius
norm at most β √d. The same quantity bounds the Euclidean norm after full
vectorization. The bound does not depend on the unknown eigenspaces.
-/

noncomputable section

open Matrix
open scoped BigOperators
namespace GMM.WarmStart
open WellConditioned SampleSplit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem vec_norm_sq (Q : Matrix ι ι ℝ) : ‖vec Q‖ ^ 2 = frobSq Q := by
  simp [vec, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, frobSq]

theorem vec_norm_le (Q : Matrix ι ι ℝ) {α β : ℝ}
    (hQ : Q.IsHermitian) (hband : InBand Q α β) (ha : 0 < α) (hab : α ≤ β) :
    ‖vec Q‖ ≤ β * Real.sqrt (Fintype.card ι : ℝ) := by
  let U := Whitening.basisMatrix Q hQ
  have hu : U.transpose * U = 1 := Whitening.basis_left Q hQ
  have hv : U * U.transpose = 1 := Whitening.basis_right Q hQ
  have hd : Clipping.rotate U Q = diagonal hQ.eigenvalues :=
    (congrArg (Clipping.rotate U) (Whitening.diagonalization Q hQ)).trans
      (Clipping.rotate_back U _ hu)
  have hs (i : ι) : α ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ β := by
    simpa only [hd, Matrix.diagonal_apply_eq] using
      Clipping.rotate_diag_mem U Q hu hband i
  have hsq : ‖vec Q‖ ^ 2 ≤ (β * Real.sqrt (Fintype.card ι : ℝ)) ^ 2 := by
    rw [vec_norm_sq, ← Clipping.rotate_isometry U Q hv, hd,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ = ∑ i, (hQ.eigenvalues i) ^ 2 := by
        rw [Clipping.frob_trace, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, pow_two]
      _ ≤ ∑ _i : ι, β ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (ha.le.trans (hs i).1) (hs i).2 2
      _ = _ := by simp [mul_comm]
  have hnn := mul_nonneg (ha.le.trans hab) (Real.sqrt_nonneg (Fintype.card ι : ℝ))
  nlinarith only [hsq, hnn, norm_nonneg (vec Q)]

/-- This is the radius premise of cov_hit, with only public parameters
remaining in the numerical inequality. -/
theorem cov_radius (A : White ι) {α β D R : ℝ}
    (hband : InBand (covariance A) α β) (ha : 0 < α) (hab : α ≤ β)
    (hR : β * Real.sqrt (Fintype.card ι : ℝ) ≤ D * R) :
    ‖vec (covariance A)‖ ≤ D * R :=
  (vec_norm_le _ (cov_symm A) hband ha hab).trans hR

end GMM.WarmStart

end

/-! ## PopulationReduction -/
/-!
# Two-stage reduction from clean population hypotheses

Each call has a clean experiment and a random mask, independent of that
experiment. This interface can be instantiated separately for the means
and for lifted independent differences. The data read by the algorithm
are the same throughout the proof. Rows off the mask can be arbitrary.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace GMM.WarmStart
open Anchors SampleSplit WellConditioned

variable {Ω Ξ ι I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [Fintype ι] {n m h l : ℕ}

/-- Explicit distributional assumptions for one component of one batch.
The G field denotes the population second moment of the h-fold tensor.
No field assumes an empirical certificate or the success of a call. -/
structure Population (P : Measure Ω) (x : Ω → Fin n → V ι) (μ : V ι)
    (s : Ω → Finset (Fin n)) (B f : ℝ) (h : ℕ) where
  law : Measure (Fin n → V ι)
  prob : IsProbabilityMeasure law
  clean : Ω → Fin n → V ι
  preserve : MeasurePreserving clean P law
  agree : ∀ ω a, a ∈ s ω → x ω a = clean ω a
  measurable : ∀ g, MeasurableSet {ω | s ω = g}
  independent : ∀ g T, MeasurableSet T → IndepSet {ω | s ω = g} (clean ⁻¹' T) P
  labels : Fin n → Set Ω
  mask : ∀ ω a, a ∈ s ω ↔ ω ∈ labels a
  measurableLabel : ∀ a, MeasurableSet (labels a)
  iidLabel : iIndepFun (fun a => (labels a).indicator (fun _ => (1:ℝ))) P
  mass : ∀ a, 2*f ≤ P.real (labels a)
  countBudget : 2 * Real.log 800 / (2*f)^2 ≤ n
  G : (Fin h → ι) → (Fin h → ι) → ℝ
  b : ℝ
  t : ℝ
  M : ℝ
  ht : 0 < t
  hM : 0 ≤ M
  certificate : SOS (MvPolynomial.C b * radiusPoly ι ^ h - gramForm (tensorPoly ι h) G)
  slack : b + t ≤ B ^ (2*h)
  rows : ∀ a c, a ≠ c → IndepFun (fun z => z a) (fun z => z c) law
  integrable : ∀ a, Integrable (fun z => ‖z a - μ‖ ^ (4*h)) law
  raw : ∀ a, (∫ z, ‖z a - μ‖ ^ (4*h) ∂law) ≤ M
  moments : ∀ a i j, (∫ z, outerTensor (z a - μ) h i j ∂law) = G i j
  gramBudget : M / (f * n) / t^2 ≤ 1/400

theorem Population.failure {x : Ω → Fin n → V ι} {μ : V ι} {s : Ω → Finset (Fin n)}
    {B f : ℝ} (p : Population P x μ s B f h) (hf : 0 < f) (hn : 0 < n) :
    P.real {ω | ¬valid (x ω) μ (s ω) B f h} ≤ 1/200 := by
  let _ : IsProbabilityMeasure p.law := p.prob
  have hc := count_failure (P := P) s hn p.labels p.mask p.measurableLabel
    p.iidLabel hf p.mass p.countBudget
  exact valid_failure x μ s p.clean p.preserve (fun a z => z a) p.agree p.measurable
    p.independent p.G hf hn p.ht p.hM p.certificate p.slack (fun a => measurable_pi_apply a)
    p.rows p.integrable p.raw p.moments p.gramBudget hc

variable [Nonempty ι] [DecidableEq ι] [Fintype I] [Nonempty I] [NeZero l] [NeZero n]

/-- Conditional version of Theorem 1.5. The external algorithm is in the
two ListGuarantee fields of r. Population hypotheses include the actual
linear and lifted moment laws needed to invoke the empirical transfer.
The derived random lists are given by references r Y. -/
theorem fit_from_population (r : Settings n m h ι)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (Y : Fin l → Ω → Batch n m ι) (s t : I → Fin l → Ω → Finset (Fin n))
    (hband : ∀ i, InBand (covariance (A i)) r.α r.β)
    (hr : r.β * Real.sqrt (Fintype.card ι : ℝ) ≤ r.D * r.R)
    (hs : ∀ i b, Population P (fun ω => (Y b ω).x)
      (WithLp.toLp 2 (μ i)) (s i b) r.B (2*r.a) h)
    (ht : ∀ i b, Population P (fun ω => lifted (Y b ω))
      (vec (covariance (A i))) (t i b) r.D r.c h)
    (hsel : ∀ i b g, MeasurableSet {ω |
      near (Y b ω).x (WithLp.toLp 2 (μ i)) (s i b ω) r.B = g})
    (hdraw : ∀ i b g, IndepSet
      {ω | near (Y b ω).x (WithLp.toLp 2 (μ i)) (s i b ω) r.B = g}
      {ω | ∀ j, (Y b ω).draw j ∉ g} P)
    (hunif : ∀ b u, P.real {ω | (Y b ω).draw = u} = 1 / (n:ℝ)^m)
    (hlen : Real.log 100 ≤ m * r.a)
    (hblocks : ∀ i, iIndepSet
      (fun b => {ω | ¬∃ j, good r (A i) (μ i) (block r (Y b ω) j)}) P)
    (hl : Real.log (Fintype.card I / (δ/2)) / Real.log 50 ≤ l)
    (X : Fin (GaussianLearner.sampleCount (J := Fin l × Slots r) (ι := ι)
      (WellConditioned.degree ε (r.β/r.α) r.H) ε (δ/2)) → Ξ → ι → ℝ)
    (hind : iIndepFun X Q) (hmeas : ∀ i, Measurable (X i))
    (hlaw : ∀ i, Q.map (X i) = (GaussianLearner.targetDensity w hw hsum A μ).toMeasure)
    (hB : ∀ j i k, Measurable (fun ω =>
      LinearMap.toMatrix' (references r Y ω j).1.toLinearMap i k))
    (hν : ∀ j i, Measurable (fun ω => (references r Y ω j).2 i)) :
    (P.prod Q).real (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (references r Y) (WellConditioned.degree ε (r.β/r.α) r.H) ε hε hε1 X) ≤ δ := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  refine fit r w hw hsum A μ ε δ hε hε1 hδ Y s t hband
    (fun i => cov_radius (A i) (hband i) r.hα r.hβ hr) ?_ ?_ ?_
    hblocks hl X hind (fun i => (hmeas i).aemeasurable) hlaw ?_
  · exact fun i b => (hs i b).failure (mul_pos (by norm_num) r.ha) hn
  · exact fun i b => (ht i b).failure r.hc hn
  · exact fun i b => anchor_term r (Y b) (μ i) (s i b)
      (hsel i b) (hdraw i b) (hunif b) hlen
  · exact MeasurableFit.gaussian_failureEvent_measurable w hw hsum A μ (references r Y)
      _ ε hε hε1 X hB hν hmeas

end GMM.WarmStart

end

/-! ## IKCoverage -/
/-!
# Explicit form of Lemma C.1

The coverage output can be used without running a density fit. The repetition
count is bounded directly in terms of the known lower weight and confidence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace GMM.IKReduction
open SampleSplit MainResults ListReduction

variable {I : Type*} [Fintype I] [Nonempty I]

/-- For the same confidence as in the lemma, a known weight floor suffices to
choose the repetition count, even without using the exact component count. -/
theorem repetitions_le (w : I → ℝ) (hsum : ∑ i, w i = 1)
    {wmin δ : ℝ} (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i) (hδ : 0 < δ) :
    repetitions (Fintype.card I) δ ≤ Nat.ceil (Real.log (1 / (wmin * δ)) / Real.log 50) := by
  have hcard : (Fintype.card I : ℝ) * wmin ≤ 1 := by
    calc
      _ = ∑ _i : I, wmin := by simp
      _ ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => hlower i
      _ = 1 := hsum
  have harg : (Fintype.card I : ℝ) / δ ≤ 1 / (wmin * δ) := by
    rw [div_le_div_iff₀ hδ (mul_pos hmin hδ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard hδ.le
  unfold repetitions
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) harg) (Real.log_pos (by norm_num : (1:ℝ) < 50)).le)

variable {ι J Seed Ω : Type*} {m s : ℕ}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableSpace Seed]

/-- Lemma C.1 with the single-block guarantee of Proposition C.2 as a
parameter. No fitting samples, successful-list premise or matching are
provided. The output uses all s lists, each indexed by J. -/
theorem coverage (hm : 0 < m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (wmin Δ δ : ℝ) (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i)
    (hΔ : 1 ≤ Δ) (hδ : 0 < δ)
    (decode : Decoder Seed J ι m) (ν : Measure Seed)
    (hstrong : Strong P ν decode (Batch I ι m) (wmin/2) Δ)
    (block : Fin s → Ω → Batch I ι m × Seed)
    (hblocks : iIndepFun block P)
    (hrows : ∀ t, iIndepFun (fun j ω => (block t ω).1 j) P)
    (hmeasRow : ∀ t j, Measurable (fun ω => (block t ω).1 j))
    (hprob : ∀ t j i, P.real {ω | ((block t ω).1 j).1 = i} = w i)
    (hlawRow : ∀ t j i, P.map (fun ω => ((block t ω).1 j).2 i) =
      (AffineHermite.gaussianDensity (A i) (μ i)).toMeasure)
    (hlabel : ∀ t j i (S : Set (ι → ℝ)), MeasurableSet S →
      IndepSet {ω | ((block t ω).1 j).1 = i} {ω | ((block t ω).1 j).2 i ∈ S} P)
    (hms : ∀ t, Measurable (fun ω => (block t ω).2))
    (hcoin : ∀ t, IndepFun (fun ω => (block t ω).1) (fun ω => (block t ω).2) P)
    (hseed : ∀ t, P.map (fun ω => (block t ω).2) = ν)
    (hbad : ∀ i, MeasurableSet {z : Batch I ι m × Seed |
      ¬∃ j, IK (A i) (μ i) Δ (decode z.2 (observations z.1) j)})
    (hmass : 2 * Real.log 200 / wmin^2 ≤ m)
    (hs : Real.log (Fintype.card I / δ) / Real.log 50 ≤ s) :
    (∀ t, iIndepFun (fun j ω => observations (block t ω).1 j) P ∧
      ∀ j (S : Set (ι → ℝ)), MeasurableSet S →
        P.real {ω | observations (block t ω).1 j ∈ S} =
          (GaussianLearner.targetDensity w hw hsum A μ).toMeasure.real S) ∧
    P.real {ω | ¬∀ i, ∃ j : Fin s × J,
      GaussianLearner.Coverage (A i) (lists decode block j.1 ω j.2).1
        (μ i) (lists decode block j.1 ω j.2).2 Δ} ≤ δ := by
  classical
  constructor
  · intro t
    refine ⟨(hrows t).comp (fun _ => selectRow) (fun _ => selectRow_measurable), ?_⟩
    intro j S hS
    exact selected_mass w hw hsum A μ _ (hmeasRow t j) (hprob t j) (hlawRow t j)
      S hS (fun i => hlabel t j i S hS)
  let E (i : I) (t : Fin s) (j : Fin m) := {ω | ((block t ω).1 j).1 = i}
  have he (i : I) (t : Fin s) (j : Fin m) : MeasurableSet (E i t j) :=
    (hmeasRow t j).fst (measurableSet_singleton i)
  have hi (i : I) (t : Fin s) :
      iIndepFun (fun j => (E i t j).indicator (fun _ => (1:ℝ))) P := by
    let g : Row I ι → ℝ := fun r => ({i} : Set I).indicator (fun _ => (1:ℝ)) r.1
    have hg : Measurable g := (measurable_const.indicator (measurableSet_singleton i)).comp
      measurable_fst
    have heq : (fun j => (E i t j).indicator (fun _ => (1:ℝ))) =
        (fun j ω => g ((block t ω).1 j)) := by
      funext j ω
      by_cases h : ((block t ω).1 j).1 = i <;> simp [E, g, h]
    rw [heq]
    exact (hrows t).comp (fun _ => g) (fun _ => hg)
  have hle : wmin/2 ≤ 1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have hb := Finset.single_le_sum (s := Finset.univ) (f := w)
      (fun j _ => hw j) (Finset.mem_univ i)
    linarith [hlower i]
  have hfail := ListReduction.from_single_calls (P := P) hm (lists decode block)
    (fun i => IK (A i) (μ i) Δ) E he hi hmin
    (fun i t j => (hlower i).trans_eq (hprob t j i).symm) hmass
    (fun i t => one_call decode ν (fun ω => (block t ω).1) (fun ω => (block t ω).2)
      i (A i) (μ i) hle hstrong (hrows t) (hmeasRow t)
      (fun j => hlawRow t j i) (hms t) (hcoin t) (hseed t))
    (fun i => independent_tests block hblocks (hbad i)) hδ hs
  refine (measureReal_mono ?_).trans hfail
  intro ω hwbad hwgood
  apply hwbad
  intro i
  obtain ⟨j,hj⟩ := hwgood i
  exact ⟨j,hj.coverage hΔ⟩

end GMM.IKReduction

end

/-! ## IKMeasurable -/
/-!
# Appendix C. Measurability of the geometric test

The infinitely many directional inequalities define a closed set of
covariance and center entries. This yields a measurable test without
postulating a measurable intersection over all directions.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace GMM.IKMeasurable
open SampleSplit MainResults WellConditioned

variable {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 800000 in
theorem inverse_entry (B : Ω → White ι)
    (hB : ∀ i k, Measurable (fun ω => LinearMap.toMatrix' (B ω).toLinearMap i k))
    (i k : ι) : Measurable (fun ω => LinearMap.toMatrix' (B ω).symm.toLinearMap i k) := by
  let W := fun ω => LinearMap.toMatrix' (B ω).toLinearMap
  have he (ω : Ω) : LinearMap.toMatrix' (B ω).symm.toLinearMap = (W ω)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    have hid : (B ω).symm.toLinearMap.comp (B ω).toLinearMap = LinearMap.id := by
      ext x j
      simp
    unfold W
    rw [← LinearMap.toMatrix'_comp, hid, LinearMap.toMatrix'_id]
  have hm : Measurable (fun ω i k => LinearMap.toMatrix' (B ω).toLinearMap i k) :=
    Measurable.of_eval fun i => Measurable.of_eval (hB i)
  have hmat : Continuous (fun M : ι → ι → ℝ => Matrix.of M) := by
    exact continuous_id
  have ha' : Continuous (fun M : ι → ι → ℝ => fun a b => (Matrix.of M).adjugate a b) :=
    hmat.matrix_adjugate
  have ha : Continuous (fun M : ι → ι → ℝ => (Matrix.of M).adjugate i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp ha')
  simp_rw [he, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (hmat.matrix_det.measurable.comp hm).inv.mul (ha.measurable.comp hm)

theorem cov_entry (B : Ω → White ι)
    (hI : ∀ i k, Measurable (fun ω => LinearMap.toMatrix' (B ω).symm.toLinearMap i k))
    (i k : ι) : Measurable (fun ω => WellConditioned.covariance (B ω) i k) := by
  simp only [WellConditioned.covariance, whitening, RelativeGaussian.relativeCovariance,
    Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.measurable_fun_sum
  exact fun j _ => (hI i j).mul (hI k j)

private abbrev Data (ι : Type*) := (ι → ι → ℝ) × (ι → ℝ)

private def form (z : Data ι) (v : ι → ℝ) : ℝ :=
  ∑ i, v i * ∑ j, z.1 i j * v j

private def test (A : White ι) (μ : ι → ℝ) (Δ : ℝ) (v : ι → ℝ) (z : Data ι) : Prop :=
  let t := v ⬝ᵥ (WellConditioned.covariance A).mulVec v
  (Δ⁻¹ * form z v ≤ t ∧ t ≤ Δ * form z v) ∧
    (∑ i, v i * (μ i - z.2 i)) ^ 2 ≤ Δ * (t + form z v)

private theorem closed_directions (A : White ι) (μ : ι → ℝ) (Δ : ℝ) :
    IsClosed {z : Data ι | ∀ v, test A μ Δ v z} := by
  have he : {z : Data ι | ∀ v, test A μ Δ v z} =
      ⋂ v, {z : Data ι | test A μ Δ v z} := by
    ext z
    simp
  rw [he]
  refine isClosed_iInter fun v => ?_
  have hq : Continuous (fun z : Data ι => form z v) := by
    unfold form
    fun_prop
  have hn : Continuous (fun z : Data ι => (∑ i, v i * (μ i - z.2 i)) ^ 2) := by
    fun_prop
  let t := v ⬝ᵥ (WellConditioned.covariance A).mulVec v
  have ht : Continuous (fun _ : Data ι => t) := continuous_const
  have hd : Continuous (fun _ : Data ι => Δ) := continuous_const
  have hi : Continuous (fun _ : Data ι => Δ⁻¹) := continuous_const
  exact ((isClosed_le (hi.mul hq) ht).inter (isClosed_le ht (hd.mul hq))).inter
    (isClosed_le hn (hd.mul (ht.add hq)))

private theorem error_measurable (A : White ι) (B : Ω → White ι)
    (hB : ∀ i k, Measurable (fun ω => LinearMap.toMatrix' (B ω).toLinearMap i k)) :
    Measurable (fun ω => RelativeBounds.covarianceErrorSq A (B ω)) := by
  simp only [RelativeBounds.covarianceErrorSq, WellConditioned.relativeCovariance_eq,
    Matrix.mul_apply, Matrix.transpose_apply, whitening]
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  refine Measurable.pow_const (Measurable.sub ?_ measurable_const) 2
  apply Finset.measurable_fun_sum
  intro k _
  refine Measurable.mul ?_ (hB j k)
  apply Finset.measurable_fun_sum
  exact fun l _ => (hB i l).mul measurable_const

set_option maxHeartbeats 800000 in
theorem single (A : White ι) (μ : ι → ℝ) (Δ : ℝ) (L : Ω → Reference ι)
    (hB : ∀ i k, Measurable (fun ω => LinearMap.toMatrix' (L ω).1.toLinearMap i k))
    (hQ : ∀ i k, Measurable (fun ω => WellConditioned.covariance (L ω).1 i k))
    (hn : ∀ i, Measurable (fun ω => (L ω).2 i)) :
    MeasurableSet {ω | IK A μ Δ (L ω)} := by
  let d : Ω → Data ι := fun ω => (fun i k => WellConditioned.covariance (L ω).1 i k, (L ω).2)
  have hm : Measurable d :=
    (Measurable.of_eval fun i => Measurable.of_eval (hQ i)).prodMk (Measurable.of_eval hn)
  have he : {ω | IK A μ Δ (L ω)} =
      (d ⁻¹' {z | ∀ v, test A μ Δ v z}) ∩
        {ω | RelativeBounds.covarianceErrorSq A (L ω).1 ≤ Δ^2} := by
    ext ω
    constructor
    · intro hh
      change IK A μ Δ (L ω) at hh
      exact ⟨fun v => ⟨hh.spectral v, hh.mean v⟩, hh.frobenius⟩
    · rintro ⟨hh,hf⟩
      change ∀ v, test A μ Δ v (d ω) at hh
      exact ⟨fun v => (hh v).1, hf, fun v => (hh v).2⟩
  rw [he]
  exact (hm (closed_directions A μ Δ).measurableSet).inter
    (measurableSet_le (error_measurable A (fun ω => (L ω).1) hB) measurable_const)

theorem miss [Fintype J] (A : White ι) (μ : ι → ℝ) (Δ : ℝ)
    (L : Ω → J → Reference ι)
    (hB : ∀ j i k, Measurable (fun ω => LinearMap.toMatrix' (L ω j).1.toLinearMap i k))
    (hQ : ∀ j i k, Measurable (fun ω => WellConditioned.covariance (L ω j).1 i k))
    (hn : ∀ j i, Measurable (fun ω => (L ω j).2 i)) :
    MeasurableSet {ω | ¬∃ j, IK A μ Δ (L ω j)} := by
  have he : {ω | ¬∃ j, IK A μ Δ (L ω j)} =
      (⋃ j, {ω | IK A μ Δ (L ω j)})ᶜ := by ext; simp
  rw [he]
  exact (MeasurableSet.iUnion fun j => single A μ Δ (fun ω => L ω j)
    (hB j) (hQ j) (hn j)).compl

end GMM.IKMeasurable

end

/-! ## General -/
/-!
# General mixtures using one measurable strong decoder

The number of repetitions can be chosen from the weight floor and target
failure probability alone. All decoding is performed on observed rows and
private randomness. Measurability of the decoder entries suffices for both
the repeated list step and the independent PSD fit.
-/
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace GMM.General
open IKReduction SampleSplit MainResults

variable {I : Type*} [Fintype I] [Nonempty I]

/-- One extra repetition makes the list type nonempty by construction. -/
def blocks (wmin δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / (wmin * (δ/2))) / Real.log 50) + 1

instance (wmin δ : ℝ) : NeZero (blocks wmin δ) :=
  ⟨Nat.succ_ne_zero _⟩

theorem blocks_sufficient (w : I → ℝ) (hsum : ∑ i, w i = 1)
    {wmin δ : ℝ} (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i) (hδ : 0 < δ) :
    Real.log (Fintype.card I / (δ/2)) / Real.log 50 ≤ blocks wmin δ := by
  have hs := repetitions_le w hsum hmin hlower (by positivity : 0 < δ/2)
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ_of_le hs))

variable {Ω Ξ ι J Seed : Type*} {m : ℕ}
  [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Seed]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [Nonempty J] [DecidableEq J]

set_option maxHeartbeats 1600000 in
/-- General two-stage guarantee with measurable decoder outputs. The
external decoder must meet Proposition C.2 for m rows at fraction wmin/2.
The remaining stochastic inputs describe the latent coupling and the
independently drawn fitting rows. -/
theorem fit (hm : 0 < m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (wmin Δ ε δ : ℝ) (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i)
    (hΔ : 1 ≤ Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (decode : Decoder Seed J ι m) (ν : Measure Seed)
    (hstrong : Strong P ν decode (Batch I ι m) (wmin/2) Δ)
    (block : Fin (blocks wmin δ) → Ω → Batch I ι m × Seed)
    (hB : ∀ j i k, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      LinearMap.toMatrix' (decode z.2 z.1 j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      (decode z.2 z.1 j).2 i))
    (hblocks : iIndepFun block P)
    (hrows : ∀ t, iIndepFun (fun j ω => (block t ω).1 j) P)
    (hmeasRow : ∀ t j, Measurable (fun ω => (block t ω).1 j))
    (hprob : ∀ t j i, P.real {ω | ((block t ω).1 j).1 = i} = w i)
    (hlawRow : ∀ t j i, P.map (fun ω => ((block t ω).1 j).2 i) =
      (AffineHermite.gaussianDensity (A i) (μ i)).toMeasure)
    (hlabel : ∀ t j i (S : Set (ι → ℝ)), MeasurableSet S →
      IndepSet {ω | ((block t ω).1 j).1 = i} {ω | ((block t ω).1 j).2 i ∈ S} P)
    (hms : ∀ t, Measurable (fun ω => (block t ω).2))
    (hcoin : ∀ t, IndepFun (fun ω => (block t ω).1) (fun ω => (block t ω).2) P)
    (hseed : ∀ t, P.map (fun ω => (block t ω).2) = ν)
    (hmass : 2 * Real.log 200 / wmin^2 ≤ m)
    (X : Fin (GaussianLearner.sampleCount (J := Fin (blocks wmin δ) × J) (ι := ι)
      (GaussianLearner.degree ε Δ) ε (δ/2)) → Ξ → ι → ℝ)
    (hind : iIndepFun X Q) (hmeas : ∀ i, Measurable (X i))
    (hlaw : ∀ i, Q.map (X i) = (GaussianLearner.targetDensity w hw hsum A μ).toMeasure) :
    (∀ t, iIndepFun (fun j ω => observations (block t ω).1 j) P ∧
      ∀ j (S : Set (ι → ℝ)), MeasurableSet S →
        P.real {ω | observations (block t ω).1 j ∈ S} =
          (GaussianLearner.targetDensity w hw hsum A μ).toMeasure.real S) ∧
    (P.prod Q).real (failureEvent (GaussianLearner.targetDensity w hw hsum A μ)
      (concatenate (lists decode block)) (GaussianLearner.degree ε Δ) ε hε hε1 X) ≤ δ := by
  let R : (Fin m → ι → ℝ) × Seed → J → Reference ι := fun z => decode z.2 z.1
  let visible := fun z : Batch I ι m × Seed => (observations z.1, z.2)
  have hmobs : Measurable (observations (I := I) (ι := ι) (m := m)) :=
    Measurable.of_eval fun j => selectRow_measurable.comp (measurable_pi_apply j)
  have hvis : Measurable visible :=
    (hmobs.comp measurable_fst).prodMk measurable_snd
  have hv (t : Fin (blocks wmin δ)) : Measurable (fun ω => visible (block t ω)) := by
    have hdata : Measurable (fun ω => (block t ω).1) := Measurable.of_eval (hmeasRow t)
    exact hvis.comp (hdata.prodMk (hms t))
  have hbad (i : I) : MeasurableSet {z : Batch I ι m × Seed |
      ¬∃ j, IK (A i) (μ i) Δ (decode z.2 (observations z.1) j)} :=
    hvis (IKMeasurable.miss (A i) (μ i) Δ R hB
      (fun j => IKMeasurable.cov_entry (fun z => (R z j).1)
        (IKMeasurable.inverse_entry (fun z => (R z j).1) (hB j))) hn)
  refine IKReduction.general hm w hw hsum A μ wmin Δ ε δ hmin hlower hΔ hε hε1 hδ
    decode ν hstrong block hblocks hrows hmeasRow hprob hlawRow hlabel hms hcoin hseed
    hbad hmass (blocks_sufficient w hsum hmin hlower hδ) X hind
    (fun i => (hmeas i).aemeasurable) hlaw ?_
  exact MeasurableFit.gaussian_failureEvent_measurable w hw hsum A μ
    (concatenate (lists decode block)) (GaussianLearner.degree ε Δ) ε hε hε1 X
    (fun j i k => (hB j.2 i k).comp (hv j.1))
    (fun j i => (hn j.2 i).comp (hv j.1)) hmeas

end GMM.General

end

/-! ## GeneralResources -/
/-!
# Resource accounting for Theorem 1.3

K is a common exponent bounding a single external call and the projection
multiplier. The confidence dependence, PSD feature degree and rounded fitting
counts follow from the formulas of the actual two-stage learner.
-/

noncomputable section

open scoped BigOperators

namespace GMM.General

theorem blocks_le {wmin δ : ℝ} (hmin : 0 < wmin) (hmin1 : wmin ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (blocks wmin δ : ℝ) ≤ 2 * wmin⁻¹ * (1 + Real.log (2 / (δ/2))) := by
  have h2 : 1 ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hi : 1 ≤ wmin⁻¹ := by
    rw [← one_div, le_div_iff₀ hmin, one_mul]
    exact hmin1
  have hL : (1:ℝ)/2 ≤ Real.log 50 := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 50⁻¹)
    rw [Real.log_inv] at hl
    linarith
  have he : Real.log (1 / (wmin * (δ/2))) = Real.log wmin⁻¹ + Real.log (2 / δ) := by
    rw [show 1 / (wmin * (δ/2)) = wmin⁻¹ * (2/δ) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
  have harg : 0 ≤ Real.log (1 / (wmin * (δ/2))) := by
    rw [he]
    exact add_nonneg (Real.log_nonneg hi) (Real.log_nonneg h2)
  have hpos : 0 < Real.log 50 := by linarith
  have hdiv : Real.log (1 / (wmin * (δ/2))) / Real.log 50 ≤
      2 * Real.log (1 / (wmin * (δ/2))) := by
    apply (div_le_iff₀ hpos).mpr
    linarith [mul_le_mul_of_nonneg_left hL harg]
  have hlarge : Real.log (2/δ) ≤ Real.log (2/(δ/2)) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hc := Nat.ceil_lt_add_one (div_nonneg harg hpos.le)
  have hcost : Real.log (2/δ) ≤ wmin⁻¹ * Real.log (2 / (δ/2)) :=
    hlarge.trans (le_mul_of_one_le_left ((Real.log_nonneg h2).trans hlarge) hi)
  unfold blocks
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hmin)]

/-- Any per-block cost or list size satisfying the external polynomial
bound remains inside a common resource envelope after amplification. -/
theorem amplified_le {wmin δ d x : ℝ} {K E : ℕ}
    (hmin : 0 < wmin) (hmin1 : wmin ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 1 ≤ d) (hK : 2*K + 1 ≤ E)
    (hweight : wmin⁻¹ ≤ (d+1)^K) (hx : x ≤ (d+1)^K) :
    (blocks wmin δ : ℝ) * x ≤ Complexity.cap d E (δ/2) := by
  have hd1 : 1 ≤ d+1 := by linarith
  have hlog : 0 ≤ 1 + Real.log (2/(δ/2)) := by
    have h : 1 ≤ 2 / (δ/2) :=
      (le_div_iff₀ (by positivity : 0 < δ/2)).mpr (by linarith)
    exact add_nonneg zero_le_one (Real.log_nonneg h)
  calc
    _ ≤ (blocks wmin δ : ℝ) * (d+1)^K :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ 2 * wmin⁻¹ * (1 + Real.log (2/(δ/2))) * (d+1)^K :=
      mul_le_mul_of_nonneg_right (blocks_le hmin hmin1 hδ hδ1) (by positivity)
    _ ≤ (d+1) * (d+1)^K * (1 + Real.log (2/(δ/2))) * (d+1)^K := by
      have h : 2 * wmin⁻¹ ≤ (d+1) * (d+1)^K :=
        mul_le_mul (by linarith) hweight (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hlog) (by positivity)
    _ = (d+1)^(2*K+1) * (1 + Real.log (2/(δ/2))) := by
      rw [pow_succ, Nat.mul_comm 2 K, pow_mul]
      ring
    _ ≤ Complexity.cap d E (δ/2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 hK) hlog

def exponent (K : ℕ) (ε Δ : ℝ) : ℕ :=
  max 6 (max (2*K+1) (Nat.ceil (5000 * Δ^3 + 12 * Δ * Real.log ε⁻¹)))

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J]

/-- The sample bound is on the actual sum of the two batch lengths. The work
bound concerns the arithmetic expression in Remark 1.11, with per-call cost
T and projection multiplier L. Each use of the decoder has the same bound. -/
theorem total_resources (m K : ℕ) (wmin Δ ε δ T L : ℝ)
    (hmin : 0 < wmin) (hmin1 : wmin ≤ 1) (hΔ : 1 ≤ Δ)
    (he : 0 < ε) (he1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 1 ≤ (Fintype.card ι : ℝ))
    (hweight : wmin⁻¹ ≤ ((Fintype.card ι : ℝ)+1)^K)
    (hm : (m : ℝ) ≤ ((Fintype.card ι : ℝ)+1)^K)
    (hj : (Fintype.card J : ℝ) ≤ ((Fintype.card ι : ℝ)+1)^K)
    (hT : T ≤ ((Fintype.card ι : ℝ)+1)^K)
    (hL0 : 0 ≤ L) (hL : L ≤ ((Fintype.card ι : ℝ)+1)^K) :
    let E := exponent K ε Δ
    let D := GaussianLearner.degree ε Δ
    let d : ℝ := Fintype.card ι
    let b : ℝ := blocks wmin δ
    let n : ℝ := GaussianLearner.sampleCount (J := Fin (blocks wmin δ) × J)
      (ι := ι) D ε (δ/2)
    let R : ℝ := GaussianLearner.iterationCount (J := Fin (blocks wmin δ) × J)
      (ι := ι) D ε
    let N : ℝ := Fintype.card (TensorHermite.Index ι D)
    b * m + n ≤ (d+1)^(E*33) * (1 + Real.log (2/(δ/2)))^33 ∧
    b * T + Complexity.work (b * Fintype.card J) d N n R L ≤
      (d+1)^(E*57) * (1 + Real.log (2/(δ/2)))^57 := by
  intro E D d b n R N
  have hE : 6 ≤ E := le_max_left _ _
  have hK : 2*K + 1 ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hq : 5000 * Δ^3 + 12 * Δ * Real.log ε⁻¹ ≤ (E : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  have hD : D ≤ E := Nat.cast_le.mp ((Complexity.degree_bound he he1 hΔ).trans hq)
  have hlog : 0 ≤ Real.log ε⁻¹ := by
    apply Real.log_nonneg
    rw [← one_div, le_div_iff₀ he, one_mul]
    exact he1
  have heE : 2 * Real.log ε⁻¹ ≤ (E : ℝ) := by
    have hp : 0 < Δ := by linarith
    linarith [mul_le_mul_of_nonneg_right hΔ hlog, pow_pos hp 3]
  have hcard : (Fintype.card (Fin (blocks wmin δ) × J) : ℝ) ≤ Complexity.cap d E (δ/2) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact amplified_le hmin hmin1 hδ hδ1 hd hK hweight hj
  have hb : 1 ≤ b := by
    change 1 ≤ (blocks wmin δ : ℝ)
    exact_mod_cast (show 1 ≤ blocks wmin δ by unfold blocks; omega)
  have hc := Complexity.total_resources (J := Fin (blocks wmin δ) × J) (ι := ι)
    hd hE hD he he1 heE (by positivity : 0 < δ/2) (by linarith)
    hcard hL0 ((le_mul_of_one_le_left hL0 hb).trans
      (amplified_le hmin hmin1 hδ hδ1 hd hK hweight hL))
    (amplified_le hmin hmin1 hδ hδ1 hd hK hweight hm)
    (amplified_le hmin hmin1 hδ hδ1 hd hK hweight hT)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hc

end GMM.General

end

/-! ## RawMoments -/
/-!
# Raw moments for the two empirical Gram bounds

A finite power-mean inequality removes the ambient tensor dimension from
the moment estimate. The inputs are scalar coordinate moments and a bound
for the Frobenius norm of the true covariance. No independence of the
coordinates is needed.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GMM.WarmStart
open Anchors

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- Power mean with denominators cleared, proved by a supporting line. -/
theorem power_mean (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {k : ℕ} (hk : 0 < k) :
    (Fintype.card ι : ℝ) * (∑ i, x i)^k ≤
      (Fintype.card ι : ℝ)^k * ∑ i, (x i)^k := by
  let d : ℝ := Fintype.card ι
  let S := ∑ i, x i
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => hx i
  rcases hs.eq_or_lt with h0 | hp
  · change d * S^k ≤ d^k * ∑ i, (x i)^k
    rw [← h0, zero_pow hk.ne', mul_zero]
    exact mul_nonneg (by unfold d; positivity)
      (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    tangent (div_nonneg (mul_nonneg hd (hx i)) hp.le) k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum] at ht
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at ht
  have he : d * (∑ i, x i) / S = d := mul_div_cancel_right₀ d hp.ne'
  rw [he] at ht
  change d + (k:ℝ) * (d - d) ≤ _ at ht
  rw [sub_self, mul_zero, add_zero] at ht
  simp only [div_pow, mul_pow] at ht
  rw [← Finset.sum_div, ← Finset.mul_sum] at ht
  exact (le_div_iff₀ (pow_pos hp k)).mp ht

theorem norm_power_mean (z : V ι) {h : ℕ} (hh : 0 < h) :
    (Fintype.card ι : ℝ) * ‖z‖^(4*h) ≤
      (Fintype.card ι : ℝ)^(2*h) * ∑ i, (z i)^(4*h) := by
  have H := power_mean (fun i => z i ^ 2) (fun _ => sq_nonneg _) (by omega : 0 < 2*h)
  rw [← EuclideanSpace.real_norm_sq_eq] at H
  simpa only [← pow_mul, show 2*(2*h) = 4*h by omega] using H

/-- Scalar 4h moments give the exact dimension factor d^(2h). -/
theorem raw_mean [Nonempty ι] (Z : Ω → V ι) (hZ : Measurable Z)
    {h : ℕ} (hh : 0 < h) {M : ℝ}
    (hi : ∀ i, Integrable (fun ω => (Z ω i)^(4*h)) P)
    (hm : ∀ i, (∫ ω, (Z ω i)^(4*h) ∂P) ≤ M) :
    Integrable (fun ω => ‖Z ω‖^(4*h)) P ∧
    (∫ ω, ‖Z ω‖^(4*h) ∂P) ≤ (Fintype.card ι : ℝ)^(2*h) * M := by
  let d : ℝ := Fintype.card ι
  let F := fun ω => ∑ i, (Z ω i)^(4*h)
  have hd : 0 < d := by unfold d; positivity
  have hiF : Integrable F P := integrable_finsetSum _ fun i _ => hi i
  have hbound (ω : Ω) : ‖Z ω‖^(4*h) ≤ d^(2*h)/d * F ω := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
    exact norm_power_mean (Z ω) hh
  have hR := hiF.const_mul (d^(2*h)/d)
  have hL : Integrable (fun ω => ‖Z ω‖^(4*h)) P := by
    apply hR.mono' ((hZ.norm.pow_const _).aestronglyMeasurable)
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbound ω
  refine ⟨hL, (integral_mono hL hR hbound).trans ?_⟩
  have hs : (∫ ω, F ω ∂P) ≤ d * M := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)).trans_eq
      (by simp [d])
  rw [integral_const_mul]
  calc
    _ ≤ d^(2*h)/d * (d * M) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = d^(2*h) * M := by rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']

theorem liftCov_norm (y : V ι) : ‖liftCov y‖ = ‖y‖^2 := by
  have he : ‖liftCov y‖^2 = (‖y‖^2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp only [liftCov, WithLp.ofLp_toLp, mul_pow]
    rw [pow_two (∑ i, y i ^ 2), Finset.sum_mul]
    simp only [Finset.mul_sum]
  nlinarith [norm_nonneg (liftCov y), sq_nonneg ‖y‖]

theorem liftCov_moment_bound (y : V ι) (Q : Matrix ι ι ℝ) {R : ℝ}
    (hR : ‖vec Q‖ ≤ R) (h : ℕ) :
    ‖liftCov y - vec Q‖^(4*h) ≤ (2:ℝ)^(4*h) * (‖y‖^(4*(2*h)) + R^(4*h)) := by
  have hRp := (norm_nonneg (vec Q)).trans hR
  have hs : ‖liftCov y - vec Q‖ ≤ ‖y‖^2 + R := by
    refine (norm_sub_le _ _).trans ?_
    rw [liftCov_norm]
    exact add_le_add le_rfl hR
  rw [show 4*(2*h) = 2*(4*h) by omega, pow_mul ‖y‖ 2]
  rcases le_total (‖y‖^2) R with he | he
  · have hm : ‖liftCov y - vec Q‖ ≤ 2*R := by linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) hm (4*h)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have hm : ‖liftCov y - vec Q‖ ≤ 2*‖y‖^2 := by linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) hm (4*h)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Coordinate moments of order 8h suffice for the lifted covariance input.
The fourth power of the dimension per unit h is incurred only once. -/
theorem raw_covariance [Nonempty ι] [IsProbabilityMeasure P]
    (Y : Ω → V ι) (hY : Measurable Y) (Q : Matrix ι ι ℝ) {R : ℝ}
    (hR : ‖vec Q‖ ≤ R) {h : ℕ} (hh : 0 < h) {M : ℝ}
    (hi : ∀ i, Integrable (fun ω => (Y ω i)^(8*h)) P)
    (hm : ∀ i, (∫ ω, (Y ω i)^(8*h) ∂P) ≤ M) :
    Integrable (fun ω => ‖liftCov (Y ω) - vec Q‖^(4*h)) P ∧
    (∫ ω, ‖liftCov (Y ω) - vec Q‖^(4*h) ∂P) ≤
      (2:ℝ)^(4*h) * ((Fintype.card ι : ℝ)^(4*h) * M + R^(4*h)) := by
  rw [show 8*h = 4*(2*h) by omega] at hi hm
  obtain ⟨hL, hU⟩ := raw_mean Y hY (by omega : 0 < 2*h) hi hm
  rw [show 2*(2*h) = 4*h by omega] at hU
  have hR' : Integrable (fun ω => (2:ℝ)^(4*h) * (‖Y ω‖^(4*(2*h)) + R^(4*h))) P :=
    (hL.add (integrable_const (R^(4*h)))).const_mul ((2:ℝ)^(4*h))
  have hf : Continuous (fun y : V ι => ‖liftCov y - vec Q‖^(4*h)) := by
    unfold liftCov
    fun_prop
  have hI : Integrable (fun ω => ‖liftCov (Y ω) - vec Q‖^(4*h)) P := by
    apply hR'.mono' (hf.measurable.comp hY).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Real.norm_eq_abs, Function.comp_apply]
    rw [abs_of_nonneg (pow_nonneg (norm_nonneg (liftCov (Y ω) - vec Q)) (4*h))]
    exact liftCov_moment_bound (Y ω) Q hR h
  refine ⟨hI, (integral_mono hI hR' (fun ω => liftCov_moment_bound (Y ω) Q hR h)).trans ?_⟩
  rw [integral_const_mul, integral_add hL (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add hU le_rfl) (by positivity)

end GMM.WarmStart

end

/-! ## QuadraticBand -/
/-!
# Spectral bounds in the sum-of-squares order

Diagonalize over the reals and substitute arbitrary polynomial input
coordinates. Each nonnegative eigenvalue contributes one weighted square.
This works in a polynomial ring with any number of variables.
-/

noncomputable section

open Matrix MvPolynomial
open scoped BigOperators

namespace GMM.Radius
open Anchors WellConditioned

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gram_square (L : Matrix ι ι ℝ) (u : ι → MvPolynomial A ℝ) :
    gramForm u (L * L.transpose) = ∑ i, (∑ j, C (L j i) * u j)^2 := by
  change gramForm u (fun i j => ∑ k, L i k * L j k) = _
  rw [gramForm_sum u Finset.univ (fun k i j => L i k * L j k)]
  exact Finset.sum_congr rfl fun k _ => gramForm_outer u (fun i => L i k)

theorem gram_diagonal (U : Matrix ι ι ℝ) (d : ι → ℝ) (u : ι → MvPolynomial A ℝ) :
    gramForm u (U * diagonal d * U.transpose) =
      ∑ k, C (d k) * (∑ i, C (U i k) * u i)^2 := by
  have he : U * diagonal d * U.transpose =
      Matrix.of (fun i j => ∑ k, d k * (U i k * U j k)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : (U * diagonal d) i k = U i k * d k := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hmul, Matrix.transpose_apply]
    ring
  rw [he]
  change gramForm u (fun i j => ∑ k, d k * (U i k * U j k)) = _
  rw [gramForm_sum u Finset.univ (fun k i j => d k * (U i k * U j k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gramForm_scale u (d k) (fun i j => U i k * U j k),
    gramForm_outer u (fun i => U i k)]

theorem gram_spectral (Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian)
    (u : ι → MvPolynomial A ℝ) :
    gramForm u Q = ∑ k, C (hQ.eigenvalues k) *
      (∑ i, C (Whitening.basisMatrix Q hQ i k) * u i)^2 :=
  (congrArg (fun M : Matrix ι ι ℝ => gramForm u M)
    (Whitening.diagonalization Q hQ)).trans (gram_diagonal _ _ u)

theorem psd_sos (M : Matrix ι ι ℝ) (hM : M.PosSemidef)
    (u : ι → MvPolynomial A ℝ) : SOS (gramForm u M) := by
  rw [gram_spectral M hM.isHermitian]
  exact SOS.sum _ fun i => (SOS.const (hM.eigenvalues_nonneg i)).mul (SOS.sq _)

theorem band_eigen (Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian) {α β : ℝ}
    (hband : InBand Q α β) (i : ι) : α ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ β := by
  let U := Whitening.basisMatrix Q hQ
  have hu : U.transpose * U = 1 := Whitening.basis_left Q hQ
  have hd : Clipping.rotate U Q = diagonal hQ.eigenvalues :=
    (congrArg (Clipping.rotate U) (Whitening.diagonalization Q hQ)).trans
      (Clipping.rotate_back U _ hu)
  simpa only [hd, Matrix.diagonal_apply_eq] using Clipping.rotate_diag_mem U Q hu hband i

theorem gram_nonneg (Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian) {α β : ℝ}
    (hband : InBand Q α β) (hα : 0 ≤ α) (u : ι → MvPolynomial A ℝ) :
    SOS (gramForm u Q) := by
  rw [gram_spectral Q hQ]
  exact SOS.sum _ fun i => (SOS.const (hα.trans (band_eigen Q hQ hband i).1)).mul (SOS.sq _)

theorem gram_contract (Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian) {α β : ℝ}
    (hband : InBand Q α β) (u : ι → MvPolynomial A ℝ) :
    SOS (C β * (∑ i, u i ^ 2) - gramForm u Q) := by
  let U := Whitening.basisMatrix Q hQ
  have hu : U * U.transpose = 1 := Whitening.basis_right Q hQ
  have hunit : (∑ i, u i ^ 2) = ∑ k, (∑ i, C (U i k) * u i)^2 := by
    rw [← gram_square U u, hu]
    simp [gramForm, Matrix.one_apply, sq]
  rw [hunit, gram_spectral Q hQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply SOS.sum
  intro i
  rw [← sub_mul, ← map_sub]
  exact (SOS.const (sub_nonneg.mpr (band_eigen Q hQ hband i).2)).mul (SOS.sq _)

/-- Columnwise version of the covariance bound, for arbitrary polynomial
coordinates. -/
theorem transpose_contract (L : Matrix ι ι ℝ) {α β : ℝ}
    (hband : InBand (L * L.transpose) α β) (u : ι → MvPolynomial A ℝ) :
    SOS (C β * (∑ i, u i ^ 2) - ∑ i, (∑ k, C (L k i) * u k)^2) := by
  have hQ : (L * L.transpose).IsHermitian := by
    show (L * L.transpose).conjTranspose = L * L.transpose
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← gram_square L u]
  exact gram_contract _ hQ hband u

/-- Apply the covariance bound to rows then columns. No symmetry of the
test matrix H is needed for this Frobenius contraction. -/
theorem sandwich_contract (L : Matrix ι ι ℝ) {α β : ℝ} (hβ : 0 ≤ β)
    (hband : InBand (L * L.transpose) α β) (H : ι → ι → MvPolynomial A ℝ) :
    SOS (C (β^2) * (∑ i, ∑ j, H i j ^ 2) -
      ∑ i, ∑ j, (∑ k, C (L k i) * ∑ l, C (L l j) * H k l)^2) := by
  let T (k j : ι) := ∑ l, C (L l j) * H k l
  have hr : SOS (C β * (∑ k, ∑ l, H k l ^ 2) - ∑ k, ∑ j, T k j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact SOS.sum _ fun k => transpose_contract L hband (H k)
  have hc : SOS (C β * (∑ k, ∑ j, T k j ^ 2) -
      ∑ i, ∑ j, (∑ k, C (L k i) * T k j)^2) := by
    have he : (∑ i, ∑ j, (∑ k, C (L k i) * T k j)^2) =
        ∑ j, ∑ i, (∑ k, C (L k i) * T k j)^2 := Finset.sum_comm
    rw [he, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact SOS.sum _ fun j => transpose_contract L hband (fun k => T k j)
  rw [map_pow]
  convert ((SOS.const hβ).mul hr).add hc using 1
  dsimp only [T]
  ring

end GMM.Radius

end

/-! ## GaussianEven -/
/-!
# The even moment identity in Claim D.3

The scalar recurrence is Stein's identity on monomials. Products of scalar
MGFs identify the moments of a linear form with those of a rescaled one-
dimensional normal. Evaluation of the population tensor Gram polynomial
then turns the scalar identities into a polynomial identity over the reals.
-/
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GMM.GaussianEven
open Anchors

section Scalar
open Polynomial HermiteGaussian

private theorem derivative_next (n : ℕ) :
    derivative ((X : Polynomial ℝ)^(n+1)) = C (n+1 : ℝ) * X^n := by
  rw [derivative_X_pow, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one]

theorem monomial_expectation (h : ℕ) :
    expectation (X ^ (2*h)) = evenMoment h := by
  induction h with
  | zero => simp [evenMoment]
  | succ h ih =>
    rw [show 2*(h+1) = (2*h+1)+1 by omega, pow_succ', stein_polynomial,
      derivative_next, expectation_C_mul, ih, evenMoment]
    simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- The standard normal has even moment (2h−1)!!, including h=0. -/
theorem integral_even (h : ℕ) :
    (∫ x : ℝ, x^(2*h) ∂gaussianReal 0 1) = evenMoment h := by
  simpa only [expectation, standardGaussian, eval_pow, eval_X] using monomial_expectation h

end Scalar

open GaussianMoments

private theorem exp_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hp : ∀ t, 0 < mgf f P t) : integrableExpSet f P = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  change Integrable (fun x => Real.exp (t * f x)) P
  by_contra hi
  have h := hp t
  rw [mgf, integral_undef hi] at h
  exact lt_irrefl _ h

theorem mgf_scaled (u t : ℝ) :
    mgf (fun x : ℝ => u*x) (gaussianReal 0 1) t = Real.exp ((t*u)^2/2) := by
  have he : mgf (fun x : ℝ => u*x) (gaussianReal 0 1) t =
      mgf (fun x : ℝ => x) (gaussianReal 0 1) (t*u) := by
    simp only [mgf, mul_assoc]
  rw [he, mgf_fun_id_gaussianReal]
  simp

variable {ι : Type*} [Fintype ι]

theorem mgf_linear (v : ι → ℝ) (t : ℝ) :
    mgf (linear v) standardGaussian t =
      Real.exp ((t^2 / 2) * ∑ i, v i ^ 2) := by
  let f (i : ι) (x : ℝ) := Real.exp (t*(v i*x))
  have he : (fun x => Real.exp (t * linear v x)) =
      (fun x : ι → ℝ => ∏ i, f i (x i)) := by
    funext x
    rw [linear, Finset.mul_sum, Real.exp_sum]
  rw [mgf, he, standardGaussian, integral_fintype_prod_eq_prod f]
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  change mgf (fun x : ℝ => v i*x) (gaussianReal 0 1) t = _
  rw [mgf_scaled]
  congr 1
  ring

theorem linear_integrable_pow (v : ι → ℝ) (n : ℕ) :
    Integrable (fun x => (linear v x)^n) standardGaussian := by
  have hp : ∀ t, 0 < mgf (linear v) standardGaussian t :=
    fun t => by rw [mgf_linear]; positivity
  exact integrable_pow_of_mem_interior_integrableExpSet (X := linear v)
    (by simp [exp_set hp]) n

theorem linear_even (v : ι → ℝ) (h : ℕ) :
    (∫ x, (linear v x)^(2*h) ∂standardGaussian) =
      evenMoment h * (∑ i, v i ^ 2)^h := by
  let u := Real.sqrt (∑ i, v i ^ 2)
  have hu : u^2 = ∑ i, v i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : mgf (linear v) standardGaussian =
      mgf (fun x : ℝ => u*x) (gaussianReal 0 1) := by
    funext t
    rw [mgf_linear, mgf_scaled, mul_pow, hu]
    congr 1
    ring
  have hp : ∀ t, 0 < mgf (linear v) standardGaussian t :=
    fun t => by rw [mgf_linear]; positivity
  have hq : ∀ t, 0 < mgf (fun x : ℝ => u*x) (gaussianReal 0 1) t :=
    fun t => by rw [mgf_scaled]; positivity
  have hm := iteratedDeriv_mgf_zero (X := linear v) (μ := standardGaussian)
    (by simp [exp_set hp]) (2*h)
  have hn := iteratedDeriv_mgf_zero (X := fun x : ℝ => u*x) (μ := gaussianReal 0 1)
    (by simp [exp_set hq]) (2*h)
  rw [he] at hm
  have hx : (∫ x, (linear v x)^(2*h) ∂standardGaussian) =
      (∫ x : ℝ, (u*x)^(2*h) ∂gaussianReal 0 1) := hm.symm.trans hn
  rw [hx]
  simp only [mul_pow, integral_const_mul, integral_even]
  rw [pow_mul, hu, mul_comm]

section Gram
open MvPolynomial

/-- Matrix factor applied to independent standard Gaussian coordinates. -/
def transform (L : Matrix ι ι ℝ) (x : ι → ℝ) : V ι :=
  WithLp.toLp 2 (L.mulVec x)

/-- The polynomial with value vᵀLLᵀv at v. -/
def covForm (L : Matrix ι ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i, (∑ j, C (L j i) * X j)^2

theorem covForm_sos (L : Matrix ι ι ℝ) : SOS (covForm L) :=
  SOS.sum _ fun _ => SOS.sq _

theorem eval_covForm_sum (L : Matrix ι ι ℝ) (v : ι → ℝ) :
    eval v (covForm L) = ∑ i, (L.transpose.mulVec v i)^2 := by
  simp only [covForm, map_sum, map_pow, map_mul, eval_C, eval_X, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct]

theorem eval_covForm (L : Matrix ι ι ℝ) (v : ι → ℝ) :
    eval v (covForm L) = v ⬝ᵥ ((L * L.transpose).mulVec v) := by
  rw [eval_covForm_sum, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, pow_two]

theorem eval_direction_transform (L : Matrix ι ι ℝ) (v x : ι → ℝ) :
    eval v (direction (transform L x)) = linear (L.transpose.mulVec v) x := by
  simp only [direction, map_sum, map_mul, eval_C, eval_X]
  change L.mulVec x ⬝ᵥ v = L.transpose.mulVec v ⬝ᵥ x
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Evaluation commutes with taking expectations of the entries of the
moment Gram matrix. This statement is distribution-free. -/
theorem eval_population_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → V ι) (h : ℕ) (v : ι → ℝ)
    (hint : ∀ i j, Integrable (fun x => outerTensor (Z x) h i j) P) :
    eval v (gramForm (tensorPoly ι h)
      (fun i j => ∫ x, outerTensor (Z x) h i j ∂P)) =
    ∫ x, eval v (direction (Z x))^(2*h) ∂P := by
  let u := tensorPoly ι h
  let a := fun i => eval v (u i)
  let F := fun (i j : Fin h → ι) (x : Ω) =>
    a i * (outerTensor (Z x) h i j * a j)
  have hi (i j : Fin h → ι) : Integrable (F i j) P :=
    ((hint i j).mul_const (a j)).const_mul (a i)
  have he (x : Ω) : eval v (direction (Z x))^(2*h) = ∑ i, ∑ j, F i j x := by
    have hp : direction (Z x) ^ (2*h) = gramForm u (outerTensor (Z x) h) := by
      rw [Nat.mul_comm 2 h, pow_mul, tensor_direction]
      exact (gramForm_outer u (tensorCoord (Z x) h)).symm
    rw [← map_pow, hp]
    simp only [gramForm, map_sum, map_mul, eval_C, Finset.mul_sum, F, a]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [gramForm, map_sum, map_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [F, a, u, integral_const_mul, integral_mul_const]

def gaussianGram (L : Matrix ι ι ℝ) (h : ℕ) (i j : Fin h → ι) : ℝ :=
  ∫ x, outerTensor (transform L x) h i j ∂standardGaussian

/-- The linear Gaussian identity holds in the polynomial ring, so it is
suitable for use inside a sum-of-squares certificate. -/
theorem linear_gram_eq (L : Matrix ι ι ℝ) (h : ℕ)
    (hint : ∀ i j, Integrable (fun x => outerTensor (transform L x) h i j) standardGaussian) :
    gramForm (tensorPoly ι h) (gaussianGram L h) = C (evenMoment h) * covForm L ^ h := by
  apply MvPolynomial.funext
  intro v
  unfold gaussianGram
  rw [eval_population_gram (transform L) h v hint, map_mul, eval_C, map_pow, eval_covForm_sum]
  simp_rw [eval_direction_transform]
  exact linear_even _ _

/-- Matrix factors supply random vectors with measurable coordinates. -/
theorem transform_measurable (L : Matrix ι ι ℝ) : Measurable (transform L) := by
  have h : Continuous (fun x : ι → ℝ => (WithLp.toLp 2 x : V ι)) := by
    apply PiLp.continuous_toLp
  have hc : Continuous (fun x : ι → ℝ => L.mulVec x) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact (h.comp hc).measurable

theorem transform_outer_integrable [Nonempty ι] (L : Matrix ι ι ℝ)
    {h : ℕ} (hh : 0 < h) (i j : Fin h → ι) :
    Integrable (fun x => outerTensor (transform L x) h i j) standardGaussian := by
  let M (k : ι) := evenMoment (2*h) * (∑ t, (L k t)^2)^(2*h)
  have hi (k : ι) : Integrable (fun x => (transform L x k)^(4*h)) standardGaussian :=
    linear_integrable_pow (fun t => L k t) _
  have hm (k : ι) : (∫ x, (transform L x k)^(4*h) ∂standardGaussian) ≤ ∑ q, M q := by
    have he : (∫ x, (transform L x k)^(4*h) ∂standardGaussian) = M k := by
      rw [show 4*h = 2*(2*h) by omega]
      exact linear_even (fun t => L k t) (2*h)
    rw [he]
    exact Finset.single_le_sum (f := M)
      (fun q _ => mul_nonneg (evenMoment_nonneg _) (by positivity)) (Finset.mem_univ _)
  have hraw := (WarmStart.raw_mean (transform L) (transform_measurable L) hh hi hm).1
  have hmeas : Measurable (fun x => outerTensor (transform L x) h i j) := by
    simpa only [Function.comp_def, sub_zero] using
      (outerTensor_measurable 0 h i j).comp (transform_measurable L)
  apply ((integrable_const (1:ℝ)).add hraw).mono' hmeas.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖outerTensor (transform L x) h i j‖ ≤ 1 + ‖transform L x‖^(4*h)
  rw [Real.norm_eq_abs, ← outer_frobSq]
  exact entry_abs_bound _ i j

/-- First SOS certificate in Claim D.3. The only distributional input
is the covariance band on the actual generating matrix. -/
theorem linear_gaussian_certificate [Nonempty ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) {α β : ℝ} (hβ : 0 ≤ β)
    (hband : WellConditioned.InBand (L * L.transpose) α β)
    {h : ℕ} (hh : 0 < h) :
    SOS (C ((2 * h * β : ℝ)^h) * radiusPoly ι ^ h -
      gramForm (tensorPoly ι h) (gaussianGram L h)) := by
  have hQ : (L * L.transpose).IsHermitian := by
    show (L * L.transpose).conjTranspose = L * L.transpose
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hb := Radius.gram_contract (L * L.transpose) hQ hband (X : ι → MvPolynomial ι ℝ)
  rw [Radius.gram_square] at hb
  exact linear_moment_certificate hβ (covForm_sos L) hb h
    (linear_gram_eq L h (transform_outer_integrable L hh))

end Gram

end GMM.GaussianEven

end

/-! ## AffineMoment -/
/-! # Population certificates for the full covariance density -/
noncomputable section

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators

namespace GMM.GaussianEven
open Anchors GaussianMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every test of a centered full-covariance Gaussian agrees with a test
of the unwhitened standard draw. -/
theorem affine_centered_integral
    (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) (f : V ι → ℝ) :
    (∫ x, f (WithLp.toLp 2 x - WithLp.toLp 2 m)
      ∂(AffineHermite.gaussianDensity A m).toMeasure) =
    ∫ z, f (transform (WellConditioned.whitening A.symm) z) ∂standardGaussian := by
  rw [Density.integral_toMeasure, RelativeGaussian.affineGaussian_integral A m
    (fun x => f (WithLp.toLp 2 x - WithLp.toLp 2 m))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [RelativeGaussian.whitening_symm_apply]
  apply congrArg f
  ext i
  simp [transform, WellConditioned.whitening, LinearMap.toMatrix'_mulVec]

/-- The polynomial SOS moment certificate for X−m when X has the same
Gaussian density used in the target mixture of the PSD learner. -/
theorem affine_linear_certificate [Nonempty ι]
    (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) {α β : ℝ} (hβ : 0 ≤ β)
    (hband : WellConditioned.InBand (WellConditioned.covariance A) α β)
    {h : ℕ} (hh : 0 < h) :
    SOS (C ((2 * h * β : ℝ)^h) * radiusPoly ι ^ h -
      gramForm (tensorPoly ι h)
        (fun i j => ∫ x, outerTensor (WithLp.toLp 2 x - WithLp.toLp 2 m) h i j
          ∂(AffineHermite.gaussianDensity A m).toMeasure)) := by
  have he (i j : Fin h → ι) :
      (∫ x, outerTensor (WithLp.toLp 2 x - WithLp.toLp 2 m) h i j
        ∂(AffineHermite.gaussianDensity A m).toMeasure) =
      gaussianGram (WellConditioned.whitening A.symm) h i j :=
    affine_centered_integral A m (fun z => outerTensor z h i j)
  simp_rw [he]
  exact linear_gaussian_certificate (WellConditioned.whitening A.symm) hβ hband hh


/-- Centering the genuine Gaussian density and taking the unwhitened
standard Gaussian draw give exactly the same probability measure. -/
theorem affine_centered_law
    (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) :
    (AffineHermite.gaussianDensity A m).toMeasure.map
      (fun x => (WithLp.toLp 2 x - WithLp.toLp 2 m : V ι)) =
    standardGaussian.map (transform (WellConditioned.whitening A.symm)) := by
  have hc : Continuous (fun x : ι → ℝ => (WithLp.toLp 2 x : V ι)) :=
    by apply PiLp.continuous_toLp
  have hx : Measurable (fun x : ι → ℝ => (WithLp.toLp 2 x - WithLp.toLp 2 m : V ι)) :=
    hc.measurable.sub measurable_const
  have hy := transform_measurable (WellConditioned.whitening A.symm)
  apply Measure.ext
  intro s hs
  have hm : Measurable (s.indicator (1 : V ι → ℝ)) :=
    (show Measurable (1 : V ι → ℝ) from measurable_const).indicator hs
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp ?_
  · exact measure_ne_top _ _
  · exact measure_ne_top _ _
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs, ← integral_indicator_one hs]
  rw [integral_map hx.aemeasurable hm.aestronglyMeasurable,
    integral_map hy.aemeasurable hm.aestronglyMeasurable]
  exact affine_centered_integral A m (s.indicator 1)

end GMM.GaussianEven

end

/-! ## PairGaussian -/
/-!
# Difference pairs from independent Gaussian draws

The orthogonal transformation (x,y) ↦ ((x−y)/√2,(x+y)/√2) preserves the
joint Gaussian law. We use this both for the lift in Appendix D and for
independent-copy symmetrization.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GMM.GaussianEven
open GaussianMoments Anchors

private def rootHalf := (Real.sqrt 2)⁻¹

private theorem rootHalf_sq : rootHalf^2 = 1/2 := by
  rw [rootHalf, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]

private theorem cancel_left (a b : ℝ) :
    rootHalf * (rootHalf * (a-b) + rootHalf * (a+b)) = a := by
  linear_combination 2 * a * rootHalf_sq

private theorem cancel_right (a b : ℝ) :
    rootHalf * (rootHalf * (a+b) - rootHalf * (a-b)) = b := by
  linear_combination 2 * b * rootHalf_sq

private theorem square_pair (a b : ℝ) :
    (rootHalf * (a-b))^2 + (rootHalf * (a+b))^2 = a^2 + b^2 := by
  rw [mul_pow, mul_pow, rootHalf_sq]
  ring

variable {ι : Type*}

private def pairEquiv (ι : Type*) :
    ((ι ⊕ ι) → ℝ) ≃ₗ[ℝ] ((ι ⊕ ι) → ℝ) where
  toFun x := Sum.elim (fun i => rootHalf * (x (.inl i) - x (.inr i)))
    (fun i => rootHalf * (x (.inl i) + x (.inr i)))
  invFun y := Sum.elim (fun i => rootHalf * (y (.inl i) + y (.inr i)))
    (fun i => rootHalf * (y (.inr i) - y (.inl i)))
  left_inv x := by
    funext i
    cases i with
    | inl i => exact cancel_left (x (.inl i)) (x (.inr i))
    | inr i => exact cancel_right (x (.inl i)) (x (.inr i))
  right_inv y := by
    funext i
    cases i with
    | inl i =>
      change rootHalf * (rootHalf * (y (.inl i) + y (.inr i)) -
        rootHalf * (y (.inr i) - y (.inl i))) = y (.inl i)
      rw [add_comm]
      exact cancel_right (y (.inr i)) (y (.inl i))
    | inr i =>
      change rootHalf * (rootHalf * (y (.inl i) + y (.inr i)) +
        rootHalf * (y (.inr i) - y (.inl i))) = y (.inr i)
      linear_combination 2 * y (.inr i) * rootHalf_sq
  map_add' x y := by
    funext i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply] <;> ring
  map_smul' c x := by
    funext i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring

variable [Fintype ι]

private theorem pairEquiv_orthogonal :
    GaussianRotation.PreservesSquares (pairEquiv ι) := by
  intro x
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => square_pair (x (.inl i)) (x (.inr i))

/-- Rotational invariance of the product standard Gaussian measure. -/
theorem rotation_law (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (ho : GaussianRotation.PreservesSquares O) :
    standardGaussian.map O = standardGaussian := by
  have hO : Measurable (O : (ι → ℝ) → (ι → ℝ)) :=
    O.toContinuousLinearEquiv.continuous.measurable
  apply Measure.ext
  intro s hs
  have hm : Measurable (s.indicator (1 : (ι → ℝ) → ℝ)) :=
    (show Measurable (1 : (ι → ℝ) → ℝ) from measurable_const).indicator hs
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp ?_
  · exact measure_ne_top _ _
  · exact measure_ne_top _ _
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs,
    ← integral_indicator_one hs, integral_map hO.aemeasurable hm.aestronglyMeasurable,
    RelativeGaussian.standardGaussian_integral_eq_weighted,
    RelativeGaussian.standardGaussian_integral_eq_weighted]
  have he := GaussianRotation.integral_comp_rotation O ho
    (fun x => TensorHermite.standardDensity x * s.indicator (1 : (ι → ℝ) → ℝ) x)
  simpa only [GaussianRotation.standardDensity_invariant O ho] using he

private def rotPair (z : (ι → ℝ) × (ι → ℝ)) :=
  ((Real.sqrt 2)⁻¹ • (z.1 - z.2), (Real.sqrt 2)⁻¹ • (z.1 + z.2))

omit [Fintype ι] in
private theorem rotPair_measurable :
    Measurable (rotPair (ι := ι)) := by
  unfold rotPair
  fun_prop

private def split (z : (ι ⊕ ι) → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => z (.inl i), fun i => z (.inr i))

private theorem split_law :
    MeasurePreserving (split (ι := ι)) standardGaussian
      (standardGaussian.prod standardGaussian) := by
  exact measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ ι => ℝ) (fun _ : ι ⊕ ι => gaussianReal 0 1)

/-- Both rotated coordinates are standard and jointly independent. -/
theorem pair_rotation_law (ι : Type*) [Fintype ι] :
    (standardGaussian (ι := ι) |>.prod standardGaussian).map
      (fun z : (ι → ℝ) × (ι → ℝ) =>
        ((Real.sqrt 2)⁻¹ • (z.1 - z.2), (Real.sqrt 2)⁻¹ • (z.1 + z.2))) =
      standardGaussian.prod standardGaussian := by
  have h := split_law (ι := ι)
  have hm : Measurable (pairEquiv ι : ((ι ⊕ ι) → ℝ) → (ι ⊕ ι) → ℝ) :=
    (pairEquiv ι).toContinuousLinearEquiv.continuous.measurable
  change (standardGaussian.prod standardGaussian).map (rotPair (ι := ι)) = _
  rw [← h.map_eq, Measure.map_map rotPair_measurable h.measurable]
  have he : rotPair ∘ split = split ∘ (pairEquiv ι) := rfl
  rw [he, ← Measure.map_map h.measurable hm, rotation_law _ pairEquiv_orthogonal]

theorem pair_first_law (ι : Type*) [Fintype ι] :
    (standardGaussian (ι := ι) |>.prod standardGaussian).map
      (fun z : (ι → ℝ) × (ι → ℝ) => (Real.sqrt 2)⁻¹ • (z.1 - z.2)) =
      standardGaussian := by
  have hr : (standardGaussian.prod standardGaussian).map (rotPair (ι := ι)) =
      standardGaussian.prod standardGaussian := pair_rotation_law ι
  change (standardGaussian.prod standardGaussian).map (Prod.fst ∘ (rotPair (ι := ι))) = _
  rw [← Measure.map_map measurable_fst rotPair_measurable, hr, Measure.map_fst_prod]
  simp

/-- Applying the same affine matrix to both members of a pair commutes
with centering by the normalized difference. -/
theorem pair_transform (L : Matrix ι ι ℝ) (x y : ι → ℝ) :
    pair (transform L x) (transform L y) =
      transform L ((Real.sqrt 2)⁻¹ • (x-y)) := by
  unfold pair transform
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub]
  rfl

theorem pair_transform_law (L : Matrix ι ι ℝ) :
    ((standardGaussian.map (transform L)).prod (standardGaussian.map (transform L))).map
      (fun z : V ι × V ι => pair z.1 z.2) = standardGaussian.map (transform L) := by
  have hm := transform_measurable L
  have hp : Measurable (fun z : V ι × V ι => pair z.1 z.2) := by unfold pair; fun_prop
  have hd : Measurable (fun z : (ι → ℝ) × (ι → ℝ) => (Real.sqrt 2)⁻¹ • (z.1 - z.2)) := by
    fun_prop
  rw [Measure.map_prod_map _ _ hm hm, Measure.map_map hp (hm.prodMap hm)]
  have he :
      ((fun z : V ι × V ι => pair z.1 z.2) ∘ Prod.map (transform L) (transform L)) =
      transform L ∘ (fun z : (ι → ℝ) × (ι → ℝ) => (Real.sqrt 2)⁻¹ • (z.1 - z.2)) := by
    funext z
    exact pair_transform L _ _
  rw [he, ← Measure.map_map hm hd, pair_first_law]

/-- The exact paired-input law for two independent draws from the same
physical Gaussian component. In particular there is no dependence on m. -/
theorem affine_pair_law [DecidableEq ι]
    (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℝ) :
    ((AffineHermite.gaussianDensity A m).toMeasure.prod
      (AffineHermite.gaussianDensity A m).toMeasure).map
      (fun z : (ι → ℝ) × (ι → ℝ) =>
        pair (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2)) =
    standardGaussian.map (transform (WellConditioned.whitening A.symm)) := by
  let c := fun x : ι → ℝ => (WithLp.toLp 2 x - WithLp.toLp 2 m : V ι)
  have hc : Measurable c := by
    have h : Continuous (fun x : ι → ℝ => (WithLp.toLp 2 x : V ι)) := by
      apply PiLp.continuous_toLp
    exact h.measurable.sub measurable_const
  have hp : Measurable (fun z : V ι × V ι => pair z.1 z.2) := by unfold pair; fun_prop
  have he : (fun z : (ι → ℝ) × (ι → ℝ) =>
      pair (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2)) =
      (fun z : V ι × V ι => pair z.1 z.2) ∘ Prod.map c c := by
    funext z
    simp only [Function.comp_apply, Prod.map, c, pair, sub_sub_sub_cancel_right]
  rw [he, ← Measure.map_map hp (hc.prodMap hc), ← Measure.map_prod_map _ _ hc hc]
  have hl : (AffineHermite.gaussianDensity A m).toMeasure.map c =
      standardGaussian.map (transform (WellConditioned.whitening A.symm)) :=
    affine_centered_law A m
  rw [hl, pair_transform_law]

end GMM.GaussianEven

end

/-! ## GaussianRaw -/
/-!
# Gaussian raw moment budgets in Appendix D

The Gaussian transform need not be diagonal. Only the upper marginal
variance bound enters the coordinate estimates. These bounds apply to
the distribution before the empirical subset is selected.
-/

noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace GMM.WarmStart

open GaussianMoments GaussianEven WellConditioned Anchors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ℝ} {h : ℕ}

omit [DecidableEq ι] in
theorem gaussian_transform_measurable (M : Matrix ι ι ℝ) :
    Measurable (transform M) := by
  have h : Continuous (fun x : ι → ℝ => (WithLp.toLp 2 x : V ι)) := by
    apply PiLp.continuous_toLp
  have hc : Continuous (fun x : ι → ℝ => M.mulVec x) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact (h.comp hc).measurable

theorem gaussian_row_bound (M : Matrix ι ι ℝ)
    (hband : InBand (M * M.transpose) α β) (i : ι) :
    (∑ j, M i j ^ 2) ≤ β := by
  have h := (Clipping.rotate_diag_mem (1 : Matrix ι ι ℝ) _ (by simp) hband i).2
  rw [Clipping.rotate, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using h

theorem gaussian_scalar_bound (M : Matrix ι ι ℝ)
    (hband : InBand (M * M.transpose) α β) (i : ι) (k : ℕ) :
    (∫ x, (transform M x i)^(2*k) ∂standardGaussian) ≤ (2*(k:ℝ)*β)^k := by
  change (∫ x, (linear (M i) x)^(2*k) ∂standardGaussian) ≤ _
  rw [linear_even, mul_pow (2*(k:ℝ)) β k]
  have hp : 0 ≤ ∑ j, M i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul (evenMoment_bound k)
    (pow_le_pow_left₀ hp (gaussian_row_bound M hband i) k)
    (pow_nonneg hp k) (by positivity)

variable [Nonempty ι]

theorem gaussian_raw_mean (M : Matrix ι ι ℝ)
    (hband : InBand (M * M.transpose) α β) (_ha : 0 < α) (_hab : α ≤ β)
    (hh : 0 < h) :
    Integrable (fun x => ‖transform M x‖^(4*h)) standardGaussian ∧
    (∫ x, ‖transform M x‖^(4*h) ∂standardGaussian) ≤
      (4*(h:ℝ)*β*Fintype.card ι)^(2*h) := by
  have hi (i : ι) : Integrable (fun x => (transform M x i)^(4*h)) standardGaussian :=
    linear_integrable_pow (M i) _
  have hm (i : ι) : (∫ x, (transform M x i)^(4*h) ∂standardGaussian) ≤
      (4*(h:ℝ)*β)^(2*h) := by
    have ht := gaussian_scalar_bound M hband i (2*h)
    rw [show 2*(2*h) = 4*h by omega, Nat.cast_mul, Nat.cast_ofNat] at ht
    rwa [show 4*(h:ℝ) = 2*(2*(h:ℝ)) by ring]
  obtain ⟨hI,hU⟩ := raw_mean (transform M) (gaussian_transform_measurable M) hh hi hm
  refine ⟨hI, hU.trans_eq ?_⟩
  rw [mul_pow (4*(h:ℝ)*β) (Fintype.card ι : ℝ), mul_comm]

theorem gaussian_raw_covariance (M : Matrix ι ι ℝ)
    (hband : InBand (M * M.transpose) α β) (ha : 0 < α) (hab : α ≤ β)
    (hh : 0 < h) :
    Integrable (fun x => ‖liftCov (transform M x) - vec (M * M.transpose)‖^(4*h))
      standardGaussian ∧
    (∫ x, ‖liftCov (transform M x) - vec (M * M.transpose)‖^(4*h) ∂standardGaussian) ≤
      (32*(h:ℝ)*β*Fintype.card ι)^(4*h) := by
  have hi (i : ι) : Integrable (fun x => (transform M x i)^(8*h)) standardGaussian :=
    linear_integrable_pow (M i) _
  have hm (i : ι) : (∫ x, (transform M x i)^(8*h) ∂standardGaussian) ≤
      (8*(h:ℝ)*β)^(4*h) := by
    have ht := gaussian_scalar_bound M hband i (4*h)
    rw [show 2*(4*h) = 8*h by omega, Nat.cast_mul, Nat.cast_ofNat] at ht
    rwa [show 8*(h:ℝ) = 2*(4*(h:ℝ)) by ring]
  have hQ : (M * M.transpose).IsHermitian := by
    show (M * M.transpose).conjTranspose = M * M.transpose
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hR := vec_norm_le _ hQ hband ha hab
  obtain ⟨hI,hU⟩ := raw_covariance (transform M) (gaussian_transform_measurable M)
    (M * M.transpose) hR hh hi hm
  refine ⟨hI, hU.trans ?_⟩
  let d : ℝ := Fintype.card ι
  let L := 8*(h:ℝ)*β*d
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
  have hb : 0 < β := ha.trans_le hab
  have hsmall : β * Real.sqrt d ≤ L := by
    have hs : Real.sqrt d ≤ d := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ d), Real.sqrt_nonneg d]
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    have h1 : β ≤ 8*(h:ℝ)*β := by nlinarith
    exact (mul_le_mul_of_nonneg_left hs hb.le).trans
      (mul_le_mul_of_nonneg_right h1 (by linarith))
  have h2 : (2:ℝ) ≤ 2^(4*h) := le_self_pow₀ (by norm_num) (by omega)
  have he : d^(4*h) * (8*(h:ℝ)*β)^(4*h) = L^(4*h) := by
    unfold L
    rw [mul_pow (8*(h:ℝ)*β) d, mul_comm]
  change 2^(4*h) * (d^(4*h) * (8*(h:ℝ)*β)^(4*h) +
    (β * Real.sqrt d)^(4*h)) ≤ (32*(h:ℝ)*β*d)^(4*h)
  rw [he]
  calc
    _ ≤ (2:ℝ)^(4*h) * (L^(4*h) + L^(4*h)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) hsmall _)) (by positivity)
    _ ≤ (2:ℝ)^(4*h) * (2^(4*h) * L^(4*h)) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (by unfold L; positivity)) (by positivity)
    _ = _ := by
      rw [← mul_pow, ← mul_pow]
      unfold L
      congr 1
      ring

end GMM.WarmStart

end

/-! ## RowLaw -/
/-!
# Marginal law transfer for the empirical certificate

A centered row only needs the distribution of the Gaussian map g. The
row need not be represented as a pointwise function of a Gaussian draw
on the original probability space.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GMM.WarmStart
open Anchors GaussianMoments

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n h : ℕ} {M : ℝ}

theorem row_law (law : Measure (Fin n → V ι)) (μ : V ι) (g : (κ → ℝ) → V ι)
    (hg : Measurable g)
    (hlaw : ∀ a, law.map (fun z => z a - μ) = standardGaussian.map g)
    (hi : Integrable (fun x => ‖g x‖^(4*h)) standardGaussian)
    (hm : (∫ x, ‖g x‖^(4*h) ∂standardGaussian) ≤ M) :
    (∀ a, Integrable (fun z => ‖z a - μ‖^(4*h)) law) ∧
    (∀ a, (∫ z, ‖z a - μ‖^(4*h) ∂law) ≤ M) ∧
    (∀ a i j, (∫ z, outerTensor (z a - μ) h i j ∂law) =
      ∫ x, outerTensor (g x) h i j ∂standardGaussian) := by
  have hX (a : Fin n) : Measurable (fun z : Fin n → V ι => z a - μ) :=
    (measurable_pi_apply a).sub measurable_const
  have hnorm : Measurable (fun v : V ι => ‖v‖^(4*h)) := measurable_id.norm.pow_const _
  have he (a : Fin n) (f : V ι → ℝ) (hf : Measurable f) :
      (∫ z, f (z a - μ) ∂law) = ∫ x, f (g x) ∂standardGaussian := by
    calc
      _ = ∫ v, f v ∂law.map (fun z => z a - μ) :=
        (integral_map (hX a).aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by
        rw [hlaw a]
        exact integral_map hg.aemeasurable hf.aestronglyMeasurable
  refine ⟨?_, fun a => (he a _ hnorm).trans_le hm, ?_⟩
  · intro a
    apply (integrable_map_measure hnorm.aestronglyMeasurable (hX a).aemeasurable).mp
    rw [hlaw a]
    exact (integrable_map_measure hnorm.aestronglyMeasurable hg.aemeasurable).mpr hi
  · intro a i j
    refine he a (fun v => outerTensor v h i j) ?_
    simpa only [sub_zero] using outerTensor_measurable (0 : V ι) h i j

end GMM.WarmStart

end

/-! ## NearMeasurable -/
/-!
# Measurability of the anchor event

Each possible set of near inliers is identified by finitely many threshold
tests and membership queries on the random mask. No test of whether an SOS
certificate exists is needed.
-/

noncomputable section

open MeasureTheory

namespace GMM.WarmStart
open Anchors

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {n : ℕ}

theorem near_measurable (x : Ω → Fin n → V ι) (μ : V ι)
    (s : Ω → Finset (Fin n)) (B : ℝ)
    (hx : ∀ a, Measurable (fun ω => x ω a))
    (hs : ∀ g, MeasurableSet {ω | s ω = g}) (g : Finset (Fin n)) :
    MeasurableSet {ω | near (x ω) μ (s ω) B = g} := by
  classical
  have hmask (a : Fin n) : MeasurableSet {ω | a ∈ s ω} := by
    have he : {ω | a ∈ s ω} =
        ⋃ t : {t : Finset (Fin n) // a ∈ t}, {ω | s ω = t.val} := by
      ext ω
      constructor
      · intro h
        exact Set.mem_iUnion.mpr ⟨⟨s ω,h⟩,rfl⟩
      · intro h
        obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
        change s ω = t.val at ht
        change a ∈ s ω
        rw [ht]
        exact t.property
    rw [he]
    exact MeasurableSet.iUnion fun t => hs t.val
  have hmem (a : Fin n) : MeasurableSet {ω | a ∈ near (x ω) μ (s ω) B} := by
    have hdist : MeasurableSet {ω | ‖x ω a - μ‖ ≤ radius ι B} :=
      measurableSet_le ((hx a).sub measurable_const).norm measurable_const
    have he : {ω | a ∈ near (x ω) μ (s ω) B} =
        {ω | a ∈ s ω} ∩ {ω | ‖x ω a - μ‖ ≤ radius ι B} := by
      ext ω
      exact Finset.mem_filter
    rw [he]
    exact (hmask a).inter hdist
  have he : {ω | near (x ω) μ (s ω) B = g} =
      ⋂ a, {ω | a ∈ near (x ω) μ (s ω) B ↔ a ∈ g} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro a
  by_cases ha : a ∈ g
  · simp only [ha, iff_true]
    exact hmem a
  · simp only [ha, iff_false]
    exact (hmem a).compl

open ProbabilityTheory

/-- An independent anchor draw is independent of the event specifying
the nearby rows, even though that event depends on the unknown center. -/
theorem near_independent {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (x : Ω → Fin n → V ι) (μ : V ι) (s : Ω → Finset (Fin n)) (B : ℝ)
    (b : Ω → Fin m → Fin n) (hx : Measurable x) (hs : Measurable s)
    (hb : Measurable b) (hind : IndepFun (fun ω => (x ω, s ω)) b P)
    (g : Finset (Fin n)) :
    IndepSet {ω | near (x ω) μ (s ω) B = g} {ω | ∀ j, b ω j ∉ g} P := by
  have hdata : MeasurableSet {z : (Fin n → V ι) × Finset (Fin n) |
      near z.1 μ z.2 B = g} :=
    near_measurable Prod.fst μ Prod.snd B
      (fun a => (measurable_pi_apply a).comp measurable_fst)
      (fun t => measurable_snd (measurableSet_singleton t)) g
  have hmiss : MeasurableSet {u : Fin m → Fin n | ∀ j, u j ∉ g} :=
    (Set.toFinite _).measurableSet
  exact (indepFun_iff_indepSet_preimage (hx.prodMk hs) hb).mp hind _ _ hdata hmiss

end GMM.WarmStart

end

/-! ## Settings -/
/-!
# Concrete parameters for the two applications of the list decoder

Here w is the lower bound on the weights, K is the decoder constant and C
is the constant in the quadratic certificate. The two decoding fractions
are w/4 and w²/2. Retention around a good anchor may lose a factor of two.
All sample allocation formulas are independent of the covariance scale.
-/
noncomputable section
open scoped BigOperators
namespace GMM.WarmStart
open Anchors

def momentOrder (w : ℝ) : ℕ := Nat.ceil (Real.log (4/w^2)) + 1
def draws (w : ℝ) : ℕ := Nat.ceil (4 * Real.log 100 / w)
def rows (d h : ℕ) (w : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log 800 / (w^2)^2 + 800 * (32*(d:ℝ))^(4*h)/w^2) + 1
def repeats (w δ : ℝ) : ℕ := Nat.ceil (Real.log ((1/w)/(δ/2)) / Real.log 50) + 1

instance (w : ℝ) : NeZero (momentOrder w) := ⟨Nat.succ_ne_zero _⟩
instance (d h : ℕ) (w : ℝ) : NeZero (rows d h w) := ⟨Nat.succ_ne_zero _⟩
instance (w δ : ℝ) : NeZero (repeats w δ) := ⟨Nat.succ_ne_zero _⟩

theorem draws_enough {w : ℝ} (hw : 0 < w) :
    Real.log 100 ≤ (draws w : ℝ) * (w/4) := by
  have h := (div_le_iff₀ hw).mp (Nat.le_ceil (4 * Real.log 100 / w))
  unfold draws
  linarith

theorem repeats_enough {I : Type*} [Fintype I] [Nonempty I]
    (p : I → ℝ) (hs : ∑ i, p i = 1) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hmin : ∀ i, w ≤ p i) :
    Real.log (Fintype.card I / (δ/2)) / Real.log 50 ≤ (repeats w δ : ℝ) := by
  have hk : (Fintype.card I : ℝ) ≤ 1/w := by
    apply (le_div_iff₀ hw).mpr
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmin i))
  unfold repeats
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hk (by positivity)))
    (Real.log_nonneg (by norm_num))

variable {ι : Type*} [Fintype ι] {n m h : ℕ} {w α β C K : ℝ}

def errorFactor (C K : ℝ) : ℝ :=
  16 * (K*Real.exp 1)^2 + 2*C*K*Real.exp 1 + 1

structure Plan (ι : Type*) [Fintype ι] (n m h : ℕ) where
  w : ℝ
  α : ℝ
  β : ℝ
  K : ℝ
  C : ℝ
  hw : 0 < w
  hw1 : w ≤ 1
  hα : 0 < α
  hβ : α ≤ β
  hK : 0 ≤ K
  hC : 1 ≤ C
  order : momentOrder w ≤ h
  count : rows (Fintype.card ι) h w ≤ n
  anchors : draws w ≤ m
  means : Decoder n ι
  matrices : Decoder n (ι × ι)
  meanKS : ListGuarantee (outputs means) h K
  matrixKS : ListGuarantee (outputs matrices) h K

namespace Plan
variable (p : Plan ι n m h)

include p in
theorem hpos : 0 < h := by
  exact lt_of_lt_of_le (Nat.succ_pos _) p.order

include p in
theorem npos : 0 < n := by
  exact lt_of_lt_of_le (Nat.succ_pos _) p.count

theorem βpos : 0 < p.β := p.hα.trans_le p.hβ

theorem cpos : 0 < p.C := zero_lt_one.trans_le p.hC

theorem order_log : Real.log (4/p.w^2) ≤ (h : ℝ) := by
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le p.order))

theorem small : p.w^2 ≤ p.w := by nlinarith [p.hw,p.hw1]

theorem factor : 1 ≤ errorFactor p.C p.K := by
  unfold errorFactor
  have := p.hK
  have := p.cpos
  exact le_add_of_nonneg_left (by positivity)

def config : Settings n m h ι where
  means := p.means
  matrices := p.matrices
  a := p.w/4
  c := p.w^2/2
  B := 2 * Real.sqrt (p.β * h)
  D := 2 * p.C * p.β * h
  R := Real.sqrt (Fintype.card ι)
  K := p.K
  α := p.α
  β := p.β
  H := errorFactor p.C p.K * h
  ha := by have := p.hw; positivity
  ha1 := by linarith [p.hw1]
  hc := by have := p.hw; positivity
  hc1 := by linarith [p.small,p.hw1]
  hB := by have := p.βpos; have := p.hpos; positivity
  hD := by have := p.cpos; have := p.βpos; have := p.hpos; positivity
  hR := Real.sqrt_nonneg _
  hK := p.hK
  hα := p.hα
  hβ := p.hβ
  hH := one_le_mul_of_one_le_of_one_le p.factor (by exact_mod_cast p.hpos)
  hh := p.hpos
  hlogA := by
    have := p.hw
    rw [one_div, inv_div]
    exact (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) p.small)).trans p.order_log
  hlogC := by
    have := p.hw
    rw [one_div, inv_div]
    exact (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))).trans p.order_log
  meanScale := by
    have hb := p.βpos
    have hk := p.hK
    have hc := p.cpos
    calc
      _ = p.β * (16*(p.K * Real.exp 1)^2 * h) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hb.le
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        unfold errorFactor
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one
  covScale := by
    have hb := p.βpos
    have hk := p.hK
    have hc := p.cpos
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = p.β * ((2*p.C*p.K*Real.exp 1) * h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by unfold errorFactor; linarith [sq_nonneg (p.K * Real.exp 1)]) (by positivity)) hb.le
  meanKS := p.meanKS
  matrixKS := p.matrixKS

theorem radius_bound :
    p.config.β * Real.sqrt (Fintype.card ι : ℝ) ≤ p.config.D * p.config.R := by
  have hp := p.βpos
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  change p.β ≤ 2 * p.C * p.β * (h : ℝ)
  have hh : (1:ℝ) ≤ h := by exact_mod_cast p.hpos
  exact (le_mul_of_one_le_left hp.le (show 1 ≤ 2*p.C by linarith [p.hC])).trans
    (le_mul_of_one_le_right (by have := p.cpos; positivity) hh)

theorem anchors_bound : Real.log 100 ≤ (m:ℝ) * p.config.a :=
  (draws_enough p.hw).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.anchors)
    p.config.ha.le)

theorem mean_slack :
    (2 * (h:ℝ) * p.β)^h + (2 * (h:ℝ) * p.β)^h ≤ p.config.B ^ (2*h) := by
  have hb := p.βpos
  change _ ≤ (2 * Real.sqrt (p.β * h)) ^ (2*h)
  rw [pow_mul, mul_pow (2:ℝ) (Real.sqrt (p.β * h)) 2, Real.sq_sqrt (by positivity)]
  have h2 : (2:ℝ) ≤ 2 ^ h := le_self_pow₀ (by norm_num) (by have := p.hpos; omega)
  calc
    _ = 2 * (2 * (h:ℝ) * p.β)^h := by ring
    _ ≤ 2^h * (2 * (h:ℝ) * p.β)^h := by gcongr
    _ = _ := by rw [← mul_pow]; ring

theorem cov_slack :
    (p.C*p.β*h)^(2*h) + (p.C*p.β*h)^(2*h) ≤ p.config.D ^ (2*h) := by
  have hb := p.βpos
  have hc := p.cpos
  have h2 : (2:ℝ) ≤ 2 ^ (2*h) := le_self_pow₀ (by norm_num) (by have := p.hpos; omega)
  change _ ≤ (2*p.C*p.β*h)^(2*h)
  calc
    _ = 2 * (p.C*p.β*h)^(2*h) := by ring
    _ ≤ 2^(2*h) * (p.C*p.β*h)^(2*h) := by gcongr
    _ = _ := by rw [← mul_pow]; ring

end Plan
end GMM.WarmStart

end

/-! ## WarmMeasurable -/
/-!
# Appendix D. Independent raw blocks imply independent misses

Band membership is an arbitrary intersection of closed directional tests.
The remaining error conditions use finite sums of measurable real functions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace GMM.WarmMeasurable
open SampleSplit MainResults WellConditioned WarmStart

variable {D Ω ι : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
  {P : Measure Ω} [Fintype ι] [DecidableEq ι] {n m h l : ℕ}

omit [DecidableEq ι] in
theorem band_closed (α β : ℝ) :
    IsClosed {q : ι → ι → ℝ | InBand (Matrix.of q) α β} := by
  let E (v : ι → ℝ) := {q : ι → ι → ℝ |
    α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of q).mulVec v ∧
    v ⬝ᵥ (Matrix.of q).mulVec v ≤ β * (v ⬝ᵥ v)}
  have he : {q : ι → ι → ℝ | InBand (Matrix.of q) α β} = ⋂ v, E v := by
    ext q
    simp only [InBand, E, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  refine isClosed_iInter fun v => ?_
  have hc : Continuous (fun q : ι → ι → ℝ => v ⬝ᵥ (Matrix.of q).mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    fun_prop
  have ha : Continuous (fun _ : ι → ι → ℝ => α * (v ⬝ᵥ v)) := continuous_const
  have hb : Continuous (fun _ : ι → ι → ℝ => β * (v ⬝ᵥ v)) := continuous_const
  exact (isClosed_le ha hc).inter (isClosed_le hc hb)

set_option maxHeartbeats 800000 in
theorem single (r : Settings n m h ι) (A : White ι) (μ : ι → ℝ)
    (L : D → Reference ι)
    (hB : ∀ i k, Measurable (fun z => LinearMap.toMatrix' (L z).1.toLinearMap i k))
    (hn : ∀ i, Measurable (fun z => (L z).2 i)) :
    MeasurableSet {z | good r A μ (L z)} := by
  have hQ := IKMeasurable.cov_entry (fun z => (L z).1)
    (IKMeasurable.inverse_entry (fun z => (L z).1) hB)
  have hq : Measurable (fun z i k => WellConditioned.covariance (L z).1 i k) :=
    Measurable.of_eval fun i => Measurable.of_eval (hQ i)
  have hu : Measurable (fun z => ∑ i, (μ i - (L z).2 i)^2) := by
    apply Finset.measurable_fun_sum
    exact fun i _ => (measurable_const.sub (hn i)).pow_const 2
  have hv : Measurable (fun z => WellConditioned.frobSq
      (WellConditioned.covariance A - WellConditioned.covariance (L z).1)) := by
    simp only [WellConditioned.frobSq, Matrix.sub_apply]
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    exact fun k _ => (measurable_const.sub (hQ i k)).pow_const 2
  have hband : MeasurableSet {z | InBand (WellConditioned.covariance (L z).1) r.α r.β} :=
    hq (band_closed r.α r.β).measurableSet
  have h1 : Measurable (fun _ : D => r.β * r.H) := measurable_const
  have h2 : Measurable (fun _ : D => r.β^2 * r.H^2) := measurable_const
  exact (measurableSet_le hu h1).inter (hband.inter (measurableSet_le hv h2))

set_option maxHeartbeats 800000 in
theorem independent (r : Settings n m h ι) (A : White ι) (μ : ι → ℝ)
    (Z : Fin l → Ω → D) (read : D → Batch n m ι) (hind : iIndepFun Z P)
    (hB : ∀ j i k, Measurable (fun z =>
      LinearMap.toMatrix' (block r (read z) j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun z => (block r (read z) j).2 i)) :
    iIndepSet (fun b => {ω | ¬∃ j, good r A μ (block r (read (Z b ω)) j)}) P := by
  have hbad : MeasurableSet {z | ¬∃ j, good r A μ (block r (read z) j)} := by
    have he : {z | ¬∃ j, good r A μ (block r (read z) j)} =
        (⋃ j, {z | good r A μ (block r (read z) j)})ᶜ := by ext; simp
    rw [he]
    exact (MeasurableSet.iUnion fun j =>
      single r A μ (fun z => block r (read z) j) (hB j) (hn j)).compl
  exact IKReduction.independent_tests Z hind hbad

end GMM.WarmMeasurable

end

/-! ## Inputs -/
/-! # From Gaussian row laws to explicit empirical populations for the two decoders -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
namespace GMM.WarmStart
open Anchors SampleSplit GaussianEven GaussianMoments WellConditioned

variable {ι : Type*} [Fintype ι] {n h m : ℕ}
namespace Plan
variable (p : Plan ι n m h)

theorem row_lower :
    2 * Real.log 800 / (p.w^2)^2 +
      800 * (32*(Fintype.card ι:ℝ))^(4*h)/p.w^2 ≤ n :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le p.count))

theorem count_budget {f : ℝ} (hf : p.w^2/2 ≤ f) :
    2 * Real.log 800 / (2*f)^2 ≤ n := by
  have hw := p.hw
  have hr : 0 < Real.log 800 := Real.log_pos (by norm_num)
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity : 0 ≤
    800 * (32*(Fintype.card ι:ℝ))^(4*h)/p.w^2)).trans p.row_lower)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)

theorem gram_budget {f M t : ℝ} (hf : p.w^2/2 ≤ f) (ht : 0 < t)
    (hM : M ≤ (32*(Fintype.card ι:ℝ))^(4*h)*t^2) :
    M / (f*n) / t^2 ≤ 1/400 := by
  have hw := p.hw
  have hr : 0 < Real.log 800 := Real.log_pos (by norm_num)
  have hf' := lt_of_lt_of_le (by positivity : 0 < p.w^2/2) hf
  have hn := p.npos
  let r := (32*(Fintype.card ι:ℝ))^(4*h)
  have hbound : 800 * r / p.w^2 ≤ n :=
    le_trans (le_add_of_nonneg_left (by positivity)) p.row_lower
  have he := (div_le_iff₀ (by positivity : 0 < p.w^2)).mp hbound
  have hs : r ≤ 1/400 * (f * n) := by
    linarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [div_le_iff₀ (by positivity : 0 < t^2), div_le_iff₀ (by positivity : 0 < f * n)]
  exact hM.trans ((mul_le_mul_of_nonneg_right hs (sq_nonneg t)).trans_eq (by ring))

theorem mean_budget [Nonempty ι] :
    (4*(h:ℝ)*p.β*Fintype.card ι)^(2*h) / (2*p.config.a*n) /
      ((2*(h:ℝ)*p.β)^h)^2 ≤ 1/400 := by
  have hh := p.hpos
  have hb := p.βpos
  apply p.gram_budget (by change p.w^2/2 ≤ 2*(p.w/4); linarith [p.small]) (by positivity)
  let d : ℝ := Fintype.card ι
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
  rw [← pow_mul, Nat.mul_comm h 2]
  calc
    _ = (2*d)^(2*h)*(2*(h:ℝ)*p.β)^(2*h) := by rw [← mul_pow]; unfold d; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (by linarith : 0 ≤ 2*d)
        (show 2*d ≤ 32*d by linarith) _).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 32*d) (by omega))

theorem covariance_budget :
    (32*(h:ℝ)*p.β*Fintype.card ι)^(4*h) / (p.config.c*n) /
      ((p.C*p.β*h)^(2*h))^2 ≤ 1/400 := by
  have hh := p.hpos
  have hb := p.βpos
  have hc := p.cpos
  apply p.gram_budget le_rfl (by positivity)
  rw [← pow_mul, show 2*h*2 = 4*h by omega, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have := mul_le_mul_of_nonneg_right p.hC
    (by positivity : (0:ℝ) ≤ 32*h*p.β*Fintype.card ι)
  linarith

end Plan

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The probabilistic input to a call is an ordinary mask independent of
clean rows. Observations outside the indicated mask are unrestricted. -/
structure Inliers (P : Measure Ω) (x : Ω → Fin n → V ι) (μ : V ι)
    (s : Ω → Finset (Fin n)) (f : ℝ) where
  law : Measure (Fin n → V ι)
  prob : IsProbabilityMeasure law
  clean : Ω → Fin n → V ι
  preserve : MeasurePreserving clean P law
  agree : ∀ ω a, a ∈ s ω → x ω a = clean ω a
  measurable : ∀ g, MeasurableSet {ω | s ω = g}
  independent : ∀ g T, MeasurableSet T → IndepSet {ω | s ω = g} (clean ⁻¹' T) P
  labels : Fin n → Set Ω
  mask : ∀ ω a, a ∈ s ω ↔ ω ∈ labels a
  measurableLabel : ∀ a, MeasurableSet (labels a)
  iidLabel : iIndepFun (fun a => (labels a).indicator (fun _ => (1:ℝ))) P
  mass : ∀ a, 2*f ≤ P.real (labels a)
  rows : ∀ a c, a ≠ c → IndepFun (fun z => z a) (fun z => z c) law

def tensorMean {κ : Type*} [Fintype κ] (g : (κ → ℝ) → V ι) (h : ℕ)
    (i j : Fin h → ι) : ℝ := ∫ x, outerTensor (g x) h i j ∂standardGaussian

def Inliers.population {κ : Type*} [Fintype κ] {x : Ω → Fin n → V ι}
    {μ : V ι} {s : Ω → Finset (Fin n)} {f B b t M : ℝ}
    (u : Inliers P x μ s f) (g : (κ → ℝ) → V ι)
    (hg : Measurable g)
    (hlaw : ∀ a, u.law.map (fun z => z a - μ) = standardGaussian.map g)
    (hi : Integrable (fun x => ‖g x‖^(4*h)) standardGaussian ∧
      (∫ x, ‖g x‖^(4*h) ∂standardGaussian) ≤ M)
    (hct : 2 * Real.log 800 / (2*f)^2 ≤ n)
    (ht : 0 < t) (hM : 0 ≤ M)
    (hc : SOS (MvPolynomial.C b * radiusPoly ι ^ h -
      gramForm (tensorPoly ι h) (tensorMean g h)))
    (hslack : b+t ≤ B^(2*h)) (hsize : M / (f*n) / t^2 ≤ 1/400) :
    Population P x μ s B f h := by
  have he := row_law u.law μ g hg hlaw hi.1 hi.2
  exact ⟨u.law, u.prob, u.clean, u.preserve, u.agree, u.measurable, u.independent,
    u.labels, u.mask, u.measurableLabel, u.iidLabel, u.mass, hct,
    tensorMean g h, b, t, M, ht, hM, hc, hslack, u.rows, he.1, he.2.1, he.2.2, hsize⟩

end GMM.WarmStart

end
