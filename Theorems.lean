module

public import Reductions
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! ## IID -/
/-!
# Theorem 1.3 on ordinary independent mixture samples

The latent clean rows and labels are introduced on a finite product probability
space for the proof. Pushing forward by the visible-row map removes all latent
variables from the final risk event and the sampling law. The decoder seed and
the independent PSD fitting rows keep their original laws.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal
namespace GMM.IID
open IKReduction SampleSplit General

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {μ : Measure X} {ν : Measure Y} {m s : ℕ}

abbrev iid (n : ℕ) (μ : Measure X) : Measure (Fin n → X) :=
  Measure.pi fun _ : Fin n => μ

theorem coordinates [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {F : Ω → Fin m → X} (hF : MeasurePreserving F P (iid m μ)) :
    iIndepFun (fun i ω => F ω i) P := by
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((measurable_pi_apply i).comp hF.measurable).aemeasurable)).mpr ?_
  change P.map F = Measure.pi (fun i : Fin m => P.map fun ω => F ω i)
  rw [hF.map_eq]
  unfold iid
  congr 1
  funext i
  exact ((measurePreserving_eval (fun _ : Fin m => μ) i).comp hF).map_eq.symm

theorem pair [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω → X × Y} (hF : MeasurePreserving F P (μ.prod ν)) :
    IndepFun (fun ω => (F ω).1) (fun ω => (F ω).2) P := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    hF.measurable.fst.aemeasurable hF.measurable.snd.aemeasurable).mpr ?_
  change P.map F = (P.map (Prod.fst ∘ F)).prod (P.map (Prod.snd ∘ F))
  rw [hF.map_eq, (measurePreserving_fst.comp hF).map_eq, (measurePreserving_snd.comp hF).map_eq]

theorem map_rows [IsProbabilityMeasure ν] {f : X → Y} (hf : MeasurePreserving f μ ν) (n : ℕ) :
    MeasurePreserving (fun x : Fin n → X => fun i => f (x i)) (iid n μ) (iid n ν) :=
  measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => ν)
    (f := fun _ => f) (fun _ => hf)

variable {I ι Seed J : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def labels (w : I → ℝ) : Measure I :=
  Measure.sum fun i : I => ENNReal.ofReal (w i) • Measure.dirac i

omit [MeasurableSingletonClass I] in
theorem labels_probability (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    IsProbabilityMeasure (labels w) := by
  constructor
  rw [labels, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]

theorem labels_mass (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (i : I) :
    (labels w).real {i} = w i := by
  rw [measureReal_def, labels, Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype]
  rw [Finset.sum_eq_single i]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton i), smul_eq_mul,
      mul_one, ENNReal.toReal_ofReal (hw i)]
  · intro j _ hji
    simp [Measure.smul_apply, hji]
  · simp

variable [Fintype ι] [MeasurableSpace Seed]

abbrev components (A : I → White ι) (u : I → ι → ℝ) : Measure (I → ι → ℝ) :=
  Measure.pi fun i => (AffineHermite.gaussianDensity (A i) (u i)).toMeasure

abbrev latentRow (w : I → ℝ) (A : I → White ι) (u : I → ι → ℝ) : Measure (Row I ι) :=
  (labels w).prod (components A u)

abbrev source (s m : ℕ) (w : I → ℝ) (A : I → White ι) (u : I → ι → ℝ) (σ : Measure Seed) :=
  iid s ((iid m (latentRow w A u)).prod σ)

/-- An arbitrary pullback of the latent row has a discrete label, a clean
Gaussian for every component, and the required label independence. -/
theorem row_facts [IsProbabilityMeasure P] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (A : I → White ι) (u : I → ι → ℝ) {F : Ω → Row I ι}
    (hF : MeasurePreserving F P (latentRow w A u)) (i : I) :
    P.real {ω | (F ω).1 = i} = w i ∧
    P.map (fun ω => (F ω).2 i) = (AffineHermite.gaussianDensity (A i) (u i)).toMeasure ∧
    ∀ S : Set (ι → ℝ), MeasurableSet S →
      IndepSet {ω | (F ω).1 = i} {ω | (F ω).2 i ∈ S} P := by
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  have hf : MeasurePreserving (fun ω => (F ω).1) P (labels w) :=
    measurePreserving_fst.comp hF
  have hg : MeasurePreserving (fun ω => (F ω).2) P (components A u) :=
    measurePreserving_snd.comp hF
  refine ⟨?_, ((measurePreserving_eval
    (fun j => (AffineHermite.gaussianDensity (A j) (u j)).toMeasure) i).comp hg).map_eq, ?_⟩
  · change (P ((fun ω => (F ω).1) ⁻¹' {i})).toReal = w i
    rw [hf.measure_preimage (measurableSet_singleton i).nullMeasurableSet]
    exact labels_mass w hw i
  · intro S hS
    exact (indepFun_iff_indepSet_preimage hf.measurable hg.measurable).mp
      (pair hF) {i} ((fun x => x i) ⁻¹' S) (measurableSet_singleton i)
      ((measurable_pi_apply i) hS)

theorem visible_row (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (u : I → ι → ℝ) :
    MeasurePreserving selectRow (latentRow w A u)
      (GaussianLearner.targetDensity w hw hsum A u).toMeasure := by
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  refine ⟨selectRow_measurable, ?_⟩
  apply Measure.ext
  intro S hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply selectRow_measurable hS]
  have he := row_facts w hw hsum A u (MeasurePreserving.id (latentRow w A u))
  exact selected_mass w hw hsum A u id measurable_id
    (fun i => (he i).1) (fun i => (he i).2.1) S hS (fun i => (he i).2.2 S hS)

variable [Nonempty I] [DecidableEq ι] [Fintype J] [Nonempty J] [DecidableEq J]

/-- Public decoder applied only to observed points and independent seeds. -/
def build (decode : Decoder Seed J ι m)
    (z : Fin s → (Fin m → ι → ℝ) × Seed) (j : Fin s × J) : Reference ι :=
  decode (z j.1).2 (z j.1).1 j.2

set_option maxHeartbeats 2400000 in
/-- On the actual product of mixture-law batches, seeds, and a fresh
mixture-law fitting batch, the TV failure probability is at most δ.
The strong single-Gaussian decoder contract is used only on a latent
auxiliary space. No labels or clean component samples are observed. -/
theorem fit (hm : 0 < m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (u : I → ι → ℝ)
    (wmin Δ ε δ : ℝ) (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i)
    (hΔ : 1 ≤ Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (decode : Decoder Seed J ι m) (σ : Measure Seed) [IsProbabilityMeasure σ]
    (hstrong : Strong (source (blocks wmin δ) m w A u σ)
      σ decode (Batch I ι m) (wmin/2) Δ)
    (hB : ∀ j i k, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      LinearMap.toMatrix' (decode z.2 z.1 j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      (decode z.2 z.1 j).2 i))
    (hmass : 2 * Real.log 200 / wmin^2 ≤ m) :
    let p := GaussianLearner.targetDensity w hw hsum A u
    let b := blocks wmin δ
    let D := GaussianLearner.degree ε Δ
    let n := GaussianLearner.sampleCount (J := Fin b × J) (ι := ι) D ε (δ/2)
    let train := iid b ((iid m p.toMeasure).prod σ)
    let fresh := iid n p.toMeasure
    (train.prod fresh).real (failureEvent p (build (s := b) decode) D ε hε hε1
      (fun i : Fin n => fun z : Fin n → ι → ℝ => z i)) ≤ δ := by
  intro p b D n train fresh
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  let ρ := latentRow w A u
  let B := (iid m ρ).prod σ
  let L := source b m w A u σ
  let Y := fun t : Fin b => fun z : Fin b → Batch I ι m × Seed => z t
  let Z := fun i : Fin n => fun z : Fin n → ι → ℝ => z i
  have hb (t : Fin b) : MeasurePreserving (Y t) L B :=
    measurePreserving_eval (fun _ : Fin b => B) t
  have hd (t : Fin b) : MeasurePreserving (fun z => (Y t z).1) L (iid m ρ) :=
    measurePreserving_fst.comp (hb t)
  have hr (t : Fin b) (j : Fin m) : MeasurePreserving (fun z => (Y t z).1 j) L ρ :=
    (measurePreserving_eval (fun _ : Fin m => ρ) j).comp (hd t)
  have hrow (t : Fin b) (j : Fin m) := row_facts w hw hsum A u (hr t j)
  have hf := General.fit (P := L) (Q := fresh) hm w hw hsum A u wmin Δ ε δ
    hmin hlower hΔ hε hε1 hδ decode σ hstrong Y hB hn
    (coordinates (MeasurePreserving.id L)) (fun t => coordinates (hd t))
    (fun t j => (hr t j).measurable)
    (fun t j i => (hrow t j i).1)
    (fun t j i => (hrow t j i).2.1)
    (fun t j i => (hrow t j i).2.2)
    (fun t => (hb t).measurable.snd)
    (fun t => pair (hb t))
    (fun t => (measurePreserving_snd.comp (hb t)).map_eq)
    hmass Z (coordinates (MeasurePreserving.id fresh))
    (fun i => measurable_pi_apply i)
    (fun i => (measurePreserving_eval (fun _ : Fin n => p.toMeasure) i).map_eq)
  have hmrow : MeasurePreserving observations (iid m ρ) (iid m p.toMeasure) :=
    map_rows (visible_row w hw hsum A u) m
  have hmstage := map_rows (hmrow.prod (MeasurePreserving.id σ)) b
  have hwhole := hmstage.prod (MeasurePreserving.id fresh)
  have hfail : MeasurableSet (failureEvent p (build (s := b) decode) D ε hε hε1 Z) :=
    MeasurableFit.gaussian_failureEvent_measurable w hw hsum A u
      (build (s := b) decode) D ε hε hε1 Z
      (fun j i k => (hB j.2 i k).comp (measurable_pi_apply j.1))
      (fun j i => (hn j.2 i).comp (measurable_pi_apply j.1)) (fun i => measurable_pi_apply i)
  exact (hwhole.measureReal_preimage hfail.nullMeasurableSet).symm.trans_le hf.2

end GMM.IID

end

/-! ## PairRows -/
/-!
# The clean covariance row formed from two samples of one component

Independence is needed only for the two input observations. Each pair can
be realized on an arbitrary probability space, including the latent-column
experiment. The resulting centered row has the exact distribution used by
the population certificate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
namespace GMM.WarmStart
open Anchors GaussianMoments GaussianEven SampleSplit WellConditioned

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

theorem pair_row_measurable (x y : Ω → ι → ℝ) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => pair (WithLp.toLp 2 (x ω)) (WithLp.toLp 2 (y ω))) := by
  have h : Continuous (fun z : (ι → ℝ) × (ι → ℝ) =>
      pair (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2)) := by
    unfold pair
    fun_prop
  exact h.measurable.comp (hx.prodMk hy)

theorem lifted_row_measurable (x y : Ω → ι → ℝ) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => liftCov (pair (WithLp.toLp 2 (x ω)) (WithLp.toLp 2 (y ω)))) := by
  have h : Continuous (liftCov (ι := ι)) := by
    unfold liftCov
    fun_prop
  exact h.measurable.comp (pair_row_measurable x y hx hy)

variable [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lifted_row_law (A : White ι) (m : ι → ℝ) (x y : Ω → ι → ℝ)
    (hx : Measurable x) (hy : Measurable y)
    (hxlaw : P.map x = (AffineHermite.gaussianDensity A m).toMeasure)
    (hylaw : P.map y = (AffineHermite.gaussianDensity A m).toMeasure)
    (hind : IndepFun x y P) :
    P.map (fun ω => liftCov (pair (WithLp.toLp 2 (x ω)) (WithLp.toLp 2 (y ω))) -
      vec (WellConditioned.covariance A)) =
      standardGaussian.map (fun z => liftCov (transform (whitening A.symm) z) -
        vec (WellConditioned.covariance A)) := by
  let r := fun z : (ι → ℝ) × (ι → ℝ) => pair (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2)
  let f := fun u : V ι => liftCov u - vec (WellConditioned.covariance A)
  have hr : Measurable r := pair_row_measurable Prod.fst Prod.snd measurable_fst measurable_snd
  have hf : Measurable f := by unfold f liftCov; fun_prop
  have hxy := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp hind
  have he : P.map (r ∘ (fun ω => (x ω, y ω))) =
      standardGaussian.map (transform (whitening A.symm)) := by
    rw [← Measure.map_map hr (hx.prodMk hy), hxy, hxlaw, hylaw]
    exact affine_pair_law A m
  change P.map (f ∘ (r ∘ (fun ω => (x ω, y ω)))) =
    standardGaussian.map (f ∘ transform (whitening A.symm))
  rw [← Measure.map_map hf (hr.comp (hx.prodMk hy)), he,
    Measure.map_map hf (transform_measurable _)]

end GMM.WarmStart

end

/-! ## Mask -/
/-!
# Constructing the empirical inlier model from a label mask

The input is a clean array, measurable label events, and agreement on the
selected coordinates. The resulting inlier law is the pushforward of
the clean array. No probabilistic certificate of the observed list appears
among the hypotheses.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace GMM.WarmStart
open Anchors

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ}

def encodeMask (v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun a => v a = 1)

theorem encodeMask_measurable : Measurable (encodeMask (n := n)) := by
  have hs (g : Finset (Fin n)) : MeasurableSet {v : Fin n → ℝ | encodeMask v = g} := by
    have he : {v : Fin n → ℝ | encodeMask v = g} =
        ⋂ a, {v : Fin n → ℝ | v a = 1 ↔ a ∈ g} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, encodeMask,
        Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he]
    apply MeasurableSet.iInter
    intro a
    have hm : MeasurableSet {v : Fin n → ℝ | v a = 1} :=
      (measurable_pi_apply a) (measurableSet_singleton _)
    by_cases ha : a ∈ g
    · simp only [ha, iff_true]
      exact hm
    · simp only [ha, iff_false]
      exact hm.compl
  intro T _
  have he : encodeMask ⁻¹' T = ⋃ g : ↥T, {v : Fin n → ℝ | encodeMask v = g.val} := by
    ext v
    constructor
    · intro hv
      exact Set.mem_iUnion.mpr ⟨⟨encodeMask v, hv⟩, rfl⟩
    · intro hv
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hv
      change encodeMask v = g.val at hg
      exact Set.mem_preimage.mpr (hg.symm ▸ g.property)
  rw [he]
  exact MeasurableSet.iUnion fun g => hs g.val

def mask (E : Fin n → Set Ω) (ω : Ω) : Finset (Fin n) :=
  encodeMask (fun a => (E a).indicator (fun _ => (1:ℝ)) ω)

omit [MeasurableSpace Ω] in
theorem mem_mask (E : Fin n → Set Ω) (ω : Ω) (a : Fin n) :
    a ∈ mask E ω ↔ ω ∈ E a := by
  by_cases ha : ω ∈ E a <;> simp [mask, encodeMask, ha]

theorem mask_measurable (E : Fin n → Set Ω) (he : ∀ a, MeasurableSet (E a)) :
    Measurable (mask E) :=
  encodeMask_measurable.comp
    (show Measurable (fun ω a => (E a).indicator (fun _ => (1:ℝ)) ω) from
      Measurable.of_eval fun a => measurable_const.indicator (he a))

theorem centered_map (P : Measure Ω) (clean : Ω → Fin n → V ι)
    (hc : Measurable clean) (μ : V ι) (a : Fin n) :
    (P.map clean).map (fun z => z a - μ) = P.map (fun ω => clean ω a - μ) :=
  Measure.map_map ((measurable_pi_apply a).sub measurable_const) hc

variable [IsProbabilityMeasure P]

omit [Fintype ι] in
theorem clean_rows_independent (clean : Ω → Fin n → V ι) (hc : Measurable clean)
    (hr : iIndepFun (fun a ω => clean ω a) P) (a c : Fin n) (hac : a ≠ c) :
    IndepFun (fun z => z a) (fun z => z c) (P.map clean) := by
  have ha : Measurable (fun z : Fin n → V ι => z a) := measurable_pi_apply a
  have hb : Measurable (fun z : Fin n → V ι => z c) := measurable_pi_apply c
  have ht := (indepFun_iff_map_prod_eq_prod_map_map
    (ha.comp hc).aemeasurable (hb.comp hc).aemeasurable).mp (hr.indepFun hac)
  refine (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).mpr ?_
  rw [Measure.map_map (ha.prodMk hb) hc, Measure.map_map ha hc, Measure.map_map hb hc]
  exact ht

def inliersOfMask (x : Ω → Fin n → V ι) (μ : V ι) (E : Fin n → Set Ω)
    (f : ℝ) (clean : Ω → Fin n → V ι) (hc : Measurable clean)
    (he : ∀ a, MeasurableSet (E a))
    (hi : iIndepFun (fun a => (E a).indicator (fun _ => (1:ℝ))) P)
    (hp : ∀ a, 2*f ≤ P.real (E a))
    (hind : IndepFun (fun ω a => (E a).indicator (fun _ => (1:ℝ)) ω) clean P)
    (hr : iIndepFun (fun a ω => clean ω a) P)
    (hag : ∀ ω a, ω ∈ E a → x ω a = clean ω a) : Inliers P x μ (mask E) f where
  law := P.map clean
  prob := ⟨by rw [Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  clean := clean
  preserve := ⟨hc, rfl⟩
  agree := fun ω a ha => hag ω a ((mem_mask E ω a).mp ha)
  measurable := fun g => mask_measurable E he (measurableSet_singleton g)
  independent := by
    have hmask : IndepFun (mask E) clean P :=
      hind.comp encodeMask_measurable measurable_id
    intro g T hT
    exact (indepFun_iff_indepSet_preimage (mask_measurable E he) hc).mp hmask
      {g} T (measurableSet_singleton g) hT
  labels := E
  mask := mem_mask E
  measurableLabel := he
  iidLabel := hi
  mass := hp
  rows := clean_rows_independent clean hc hr

end GMM.WarmStart

end

/-! ## GaussianStein -/
/-!
# Multivariate Stein identities and the norm-power recurrence

Differentiation is encoded on sums of separable polynomials. A product of
one-variable integrals and the scalar Gaussian integration by parts theorem
prove the Stein identity for the whole class. We apply it to powers of the
squared Euclidean norm of a matrix-vector product.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GMM.GaussianStein
open GaussianMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Calculus
open Polynomial

private def sep (j : ι) (p : Polynomial ℝ) (q : ι → Polynomial ℝ) (x : ι → ℝ) :=
  p.eval (x j) * ∏ k ∈ Finset.univ.erase j, (q k).eval (x k)

private theorem sep_eq (j : ι) (p : Polynomial ℝ) (q : ι → Polynomial ℝ) :
    sep j p q = fun x => ∏ k, (if k = j then p else q k).eval (x k) := by
  funext x
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  unfold sep
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [ite_eq_right (Finset.mem_erase.mp hk).1]

private theorem sep_int (j : ι) (p : Polynomial ℝ) (q : ι → Polynomial ℝ) :
    Integrable (sep j p q) standardGaussian := by
  rw [sep_eq]
  have hi (k : ι) : Integrable
      (fun z => (if k = j then p else q k).eval z) (gaussianReal 0 1) :=
    HermiteGaussian.polynomial_integrable (if k = j then p else q k)
  exact Integrable.fintype_prod hi

private theorem sep_integral (j : ι) (p : Polynomial ℝ) (q : ι → Polynomial ℝ) :
    (∫ x, sep j p q x ∂standardGaussian) =
      HermiteGaussian.expectation p *
        ∏ k ∈ Finset.univ.erase j, HermiteGaussian.expectation (q k) := by
  rw [sep_eq, standardGaussian, integral_fintype_prod_eq_prod
    (fun k (z : ℝ) => (if k = j then p else q k).eval z)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true]
  apply congrArg (HermiteGaussian.expectation p * ·)
  exact Finset.prod_congr rfl fun k hk => by
    rw [ite_eq_right (Finset.mem_erase.mp hk).1]; rfl

private theorem sep_mul (j : ι) (p r : Polynomial ℝ) (q s : ι → Polynomial ℝ) :
    (fun x => sep j p q x * sep j r s x) = sep j (p*r) (fun k => q k*s k) := by
  funext x
  simp only [sep, eval_mul, Finset.prod_mul_distrib]
  ring

private inductive D (j : ι) : ((ι → ℝ) → ℝ) → ((ι → ℝ) → ℝ) → Prop where
  | atom (p : Polynomial ℝ) (q : ι → Polynomial ℝ) :
      D j (sep j p q) (sep j p.derivative q)
  | add {f a g b} : D j f a → D j g b → D j (fun x => f x + g x) (fun x => a x + b x)

variable {j : ι} {f a g b : (ι → ℝ) → ℝ}

private theorem D.const (j : ι) (c : ℝ) : D j (fun _ => c) (fun _ => 0) := by
  have ht := D.atom (j := j) (C c) (fun _ => 1)
  unfold sep at ht
  simpa using ht

private theorem D.coord (j k : ι) :
    D j (fun x => x k) (fun _ => if k = j then 1 else 0) := by
  by_cases h : k = j
  · subst k
    have ht := D.atom (j := j) X (fun _ => 1)
    unfold sep at ht
    simpa using ht
  · have he (x : ι → ℝ) :
        (∏ i ∈ Finset.univ.erase j, (if i = k then X else (1 : Polynomial ℝ)).eval (x i)) =
          x k := by
      have ht (i : ι) : (if i = k then X else (1 : Polynomial ℝ)).eval (x i) =
          if i = k then x i else 1 := by
        split <;> simp
      simp [ht, Finset.prod_ite_eq', h]
    have hu := D.atom (j := j) 1 (fun i => if i = k then X else 1)
    unfold sep at hu
    simpa only [eval_one, one_mul, he, derivative_one, eval_zero, zero_mul,
      ite_eq_right h] using hu

private theorem D.mul (hf : D j f a) (hg : D j g b) :
    D j (fun x => f x * g x) (fun x => a x * g x + f x * b x) := by
  induction hf with
  | atom p q =>
    induction hg with
    | atom r s =>
      rw [sep_mul]
      convert D.atom (j := j) (p*r) (fun k => q k * s k) using 1
      funext x
      simp only [sep, derivative_mul, eval_add, eval_mul, Finset.prod_mul_distrib]
      ring
    | add _ _ ih ik =>
      convert ih.add ik using 1 <;> funext x <;> ring
  | add _ _ ih ik =>
    convert ih.add ik using 1 <;> funext x <;> ring

private theorem D.pow (hf : D j f a) (k : ℕ) :
    D j (fun x => f x ^ k) (fun x => k * f x ^ (k-1) * a x) := by
  induction k with
  | zero => simpa using D.const j 1
  | succ k ih =>
    convert ih.mul hf using 1
    · funext x; rw [pow_succ]
    · funext x
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.cast_succ]
        ring

private theorem D.sum {I : Type*} [Fintype I] {f a : I → (ι → ℝ) → ℝ}
    (hf : ∀ i, D j (f i) (a i)) :
    D j (fun x => ∑ i, f i x) (fun x => ∑ i, a i x) := by
  classical
  suffices ∀ s : Finset I, D j (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, a i x) from
    this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using D.const j 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

private theorem D.integrable (hf : D j f a) : Integrable f standardGaussian := by
  induction hf with
  | atom p q => exact sep_int j p q
  | add _ _ ih ik => exact ih.fun_add ik

private theorem D.stein (hf : D j f a) :
    Integrable a standardGaussian ∧
    (∫ x, x j * f x ∂standardGaussian) = ∫ x, a x ∂standardGaussian := by
  induction hf with
  | atom p q =>
    refine ⟨sep_int _ _ _, ?_⟩
    have he : (fun x => x j * sep j p q x) = sep j (X*p) q := by
      funext x; simp [sep, mul_assoc]
    rw [he, sep_integral, HermiteGaussian.stein_polynomial, sep_integral]
  | add h g ih ik =>
    refine ⟨ih.1.fun_add ik.1, ?_⟩
    simp only [mul_add]
    rw [integral_add ((D.coord j j).mul h).integrable ((D.coord j j).mul g).integrable,
      integral_add ih.1 ik.1, ih.2, ik.2]

end Calculus

def y (F : ι → ι → ℝ) (x : ι → ℝ) (i : ι) := ∑ j, F i j * x j

def S (F : ι → ι → ℝ) (x : ι → ℝ) := ∑ i, y F x i ^ 2

def T (F : ι → ι → ℝ) (x : ι → ℝ) := ∑ j, (∑ i, F i j * y F x i)^2

def K (F : ι → ι → ℝ) := ∑ i, ∑ j, F i j ^ 2

private def g (F : ι → ι → ℝ) (j : ι) (x : ι → ℝ) := ∑ i, F i j * y F x i

private def d (F : ι → ι → ℝ) (j : ι) := ∑ i, F i j ^ 2

variable (F : ι → ι → ℝ)

private theorem D_y (i j : ι) : D j (fun x => y F x i) (fun _ => F i j) := by
  have he := D.sum (fun k => (D.const j (F i k)).mul (D.coord j k))
  simpa [y, mul_ite] using he

private theorem D_g (j : ι) : D j (g F j) (fun _ => d F j) := by
  have he := D.sum (fun i => (D.const j (F i j)).mul (D_y F i j))
  unfold g
  simpa [d, sq] using he

private theorem D_S (j : ι) : D j (S F) (fun x => 2 * g F j x) := by
  have he := D.sum (fun i => (D_y F i j).pow 2)
  have hd : (fun x => 2 * g F j x) =
      (fun x => ∑ i, (↑(2:ℕ) : ℝ) * y F x i ^ (2-1 : ℕ) * F i j) := by
    funext x
    rw [g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by norm_num; ring
  rw [hd]
  exact he

omit [DecidableEq ι] in
private theorem S_as_sum (x : ι → ℝ) : S F x = ∑ j, x j * g F j x := by
  simp only [g, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold S
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (∑ j, F i j * x j) * y F x i := by rw [sq]; rfl
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem S_integrable (k : ℕ) :
    Integrable (fun x => (S F x)^k) standardGaussian := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [S]
  | inr h => exact ((D_S F (Classical.choice h)).pow k).integrable

theorem T_integrable (k : ℕ) :
    Integrable (fun x => T F x * (S F x)^k) standardGaussian := by
  simp only [T, Finset.sum_mul]
  exact integrable_finsetSum _ fun j _ =>
    (((D_g F j).pow 2).mul ((D_S F j).pow k)).integrable

theorem base : (∫ x, S F x ∂standardGaussian) = K F := by
  simp_rw [S_as_sum]
  rw [integral_finsetSum _ (fun j _ => ((D.coord j j).mul (D_g F j)).integrable)]
  unfold K
  rw [Finset.sum_comm (f := fun i j => F i j ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(D_g F j).stein.2, integral_const, probReal_univ, one_smul]
  rfl

private theorem D_weight (j : ι) (k : ℕ) :
    D j (fun x => g F j x * (S F x)^(k+1))
      (fun x => d F j * (S F x)^(k+1) + 2*((k:ℝ)+1) * (g F j x ^ 2 * (S F x)^k)) := by
  convert (D_g F j).mul ((D_S F j).pow (k+1)) using 1
  funext x
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

theorem recurrence (k : ℕ) :
    (∫ x, (S F x)^(k+2) ∂standardGaussian) =
      K F * (∫ x, (S F x)^(k+1) ∂standardGaussian) +
      (2 * ((k:ℝ)+1)) * (∫ x, T F x * (S F x)^k ∂standardGaussian) := by
  have he (x : ι → ℝ) :
      (S F x)^(k+2) = ∑ j, x j * (g F j x * (S F x)^(k+1)) := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← S_as_sum]
    rw [pow_succ']
  have hi (j : ι) := (((D.coord j j).mul (D_weight F j k))).integrable
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [fun j => (D_weight F j k).stein.2]
  rw [← integral_finsetSum _ (fun j _ => (D_weight F j k).stein.1)]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((S_integrable F (k+1)).const_mul (K F))
      ((T_integrable F k).const_mul (2*((k:ℝ)+1)))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, d, K, T, g]
  rw [Finset.sum_comm (f := fun j i => F i j ^ 2)]

end GMM.GaussianStein

end

/-! ## Quadratic -/
/-!
# The independent-copy step in Claim D.3

An SOS proof of Jensen's inequality for even powers. A random polynomial
is expanded in finitely many deterministic polynomials with random coefficients.
The expected square is a polynomial SOS by factoring the coefficient Gram
matrix. No closure or positivity-to-SOS principle for nonnegative polynomials
is assumed.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators
namespace GMM.Quadratic
open Anchors
universe u
variable {ι : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def AllMoments (P : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∀ n : ℕ, Integrable (fun ω => f ω ^ n) P

theorem AllMoments.lp {f : Ω → ℝ} (hf : AllMoments P f) (k : ℕ) :
    MemLp (fun ω => f ω ^ k) 2 P := by
  apply (memLp_two_iff_integrable_sq (hf k).aestronglyMeasurable).mpr
  simp only [← pow_mul]
  exact hf _

theorem AllMoments.mul {f g : Ω → ℝ} (hf : AllMoments P f) (hg : AllMoments P g) :
    AllMoments P (fun ω => f ω * g ω) := by
  intro k
  simp only [mul_pow]
  exact (hf.lp k).integrable_mul (hg.lp k)

theorem AllMoments.integrable {f : Ω → ℝ} (hf : AllMoments P f) : Integrable f P := by
  simpa using hf 1

abbrev Form (ι : Type u) (Ω : Type*) := (ι → ℝ) → Ω → ℝ

def Expanded (P : Measure Ω) (p : Form ι Ω) : Prop :=
  ∃ (A : Type u) (_inst : Fintype A) (f : A → Ω → ℝ) (w : A → MvPolynomial ι ℝ),
    (∀ i, AllMoments P (f i)) ∧
      ∀ v ω, p v ω = ∑ i : A, f i ω * eval v (w i)

theorem Expanded.integrable {p : Form ι Ω} (hp : Expanded P p) (v : ι → ℝ) :
    Integrable (p v) P := by
  obtain ⟨A,inst,f,w,hi,he⟩ := hp
  rw [funext (he v)]
  exact integrable_finsetSum _ fun i _ => (hi i).integrable.mul_const _

theorem Expanded.mul {p q : Form ι Ω} (hp : Expanded P p) (hq : Expanded P q) :
    Expanded P (fun v ω => p v ω * q v ω) := by
  obtain ⟨A,instA,f,w,hi,he⟩ := hp
  obtain ⟨B,instB,g,z,hj,hf⟩ := hq
  refine ⟨A × B, inferInstance, fun x ω => f x.1 ω * g x.2 ω, fun x => w x.1 * z x.2,
    fun x => (hi x.1).mul (hj x.2), ?_⟩
  intro v ω
  dsimp only
  rw [he, hf, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

theorem Expanded.sub {p q : Form ι Ω} (hp : Expanded P p) (hq : Expanded P q) :
    Expanded P (fun v ω => p v ω - q v ω) := by
  obtain ⟨A,instA,f,w,hi,he⟩ := hp
  obtain ⟨B,instB,g,z,hj,hf⟩ := hq
  refine ⟨A ⊕ B, inferInstance, Sum.elim f g, Sum.elim w (fun j => -z j), ?_, ?_⟩
  · rintro (i|j)
    · exact hi i
    · exact hj j
  · intro v ω
    dsimp only
    rw [he, hf, Fintype.sum_sum_type]
    simp [sub_eq_add_neg]

theorem Expanded.one [IsProbabilityMeasure P] :
    Expanded P (fun (_ : ι → ℝ) _ => (1 : ℝ)) := by
  refine ⟨PUnit.{u+1}, inferInstance, fun _ _ => 1, fun _ => 1, ?_, ?_⟩
  · intro _ _
    exact integrable_const _
  · intro _ _
    simp

theorem Expanded.pow [IsProbabilityMeasure P] {p : Form ι Ω} (hp : Expanded P p) (n : ℕ) :
    Expanded P (fun v ω => p v ω ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Expanded.one
  | succ n ih => simp only [pow_succ]; exact ih.mul hp

theorem Expanded.directional [Fintype ι] (Y : Ω → V ι)
    (hy : ∀ i, AllMoments P (fun ω => Y ω i)) :
    Expanded P (fun v ω => eval v (direction (Y ω))) := by
  refine ⟨ι, inferInstance, fun i ω => Y ω i, X, hy, ?_⟩
  intro v ω
  simp [direction, map_sum]

/-- Entrywise integration of a random square, evaluated at an arbitrary point. -/
theorem gram_integral {A : Type*} [Fintype A] (f : A → Ω → ℝ)
    (hi : ∀ i j, Integrable (fun ω => f i ω * f j ω) P) (v : A → ℝ) :
    (∫ ω, (∑ i, f i ω * v i)^2 ∂P) =
      ∑ i, v i * (∑ j, (∫ ω, f i ω * f j ω ∂P) * v j) := by
  have he (ω : Ω) : (∑ i, f i ω * v i)^2 =
      ∑ i, ∑ j, v i * ((f i ω * f j ω) * v j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hij (i j : A) : Integrable (fun ω => v i * ((f i ω * f j ω) * v j)) P :=
    ((hi i j).mul_const (v j)).const_mul (v i)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hij i j), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, integral_mul_const]

theorem gram_psd {A : Type*} [Fintype A] (f : A → Ω → ℝ)
    (hi : ∀ i j, Integrable (fun ω => f i ω * f j ω) P) :
    (Matrix.of (fun i j => ∫ ω, f i ω * f j ω ∂P)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    simp_rw [mul_comm (f j _)]
  · intro v
    simp only [Pi.star_apply, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
    rw [← gram_integral f hi v]
    exact integral_nonneg fun _ => sq_nonneg _

def IntegralSOS (P : Measure Ω) (p : Form ι Ω) : Prop :=
  ∃ F : MvPolynomial ι ℝ, SOS F ∧ ∀ v, Integrable (p v) P ∧ eval v F = ∫ ω, p v ω ∂P

theorem Expanded.sq [IsProbabilityMeasure P] {p : Form ι Ω} (hp : Expanded P p) :
    IntegralSOS P (fun v ω => p v ω ^ 2) := by
  classical
  have hint := (hp.pow 2).integrable
  obtain ⟨A,inst,f,w,hi,he⟩ := hp
  let M := Matrix.of (fun i j => ∫ ω, f i ω * f j ω ∂P)
  have hc (i j : A) : Integrable (fun ω => f i ω * f j ω) P :=
    ((hi i).mul (hi j)).integrable
  refine ⟨gramForm w M, Radius.psd_sos M (gram_psd f hc) w, fun v => ⟨hint v, ?_⟩⟩
  simp only [he, gramForm, M, Matrix.of_apply, map_sum, map_mul, eval_C]
  exact (gram_integral f hc (fun i => eval v (w i))).symm

theorem IntegralSOS.add {p q : Form ι Ω} (hp : IntegralSOS P p) (hq : IntegralSOS P q) :
    IntegralSOS P (fun v ω => p v ω + q v ω) := by
  obtain ⟨F,hF,hp⟩ := hp
  obtain ⟨G,hG,hq⟩ := hq
  refine ⟨F + G, hF.add hG, fun v => ⟨(hp v).1.add (hq v).1, ?_⟩⟩
  rw [map_add, (hp v).2, (hq v).2, integral_add (hp v).1 (hq v).1]

theorem IntegralSOS.scale {p : Form ι Ω} (hp : IntegralSOS P p) (c : ℝ) (hc : 0 ≤ c) :
    IntegralSOS P (fun v ω => c * p v ω) := by
  obtain ⟨F,hF,hp⟩ := hp
  refine ⟨C c * F, (SOS.const hc).mul hF, fun v => ⟨(hp v).1.const_mul c, ?_⟩⟩
  rw [map_mul, eval_C, (hp v).2, integral_const_mul]

variable [IsProbabilityMeasure P]

def gap (a b : ℝ) (k : ℕ) : ℝ :=
  (a^2)^(k+1) - (b^2)^(k+1) - ((k:ℝ)+1) * (b^2)^k * (a^2-b^2)

theorem gap_succ (a b : ℝ) (k : ℕ) :
    gap a b (k+1) = a^2 * gap a b k + ((k:ℝ)+1) * (b^2)^k * (a^2-b^2)^2 := by
  simp only [gap, Nat.cast_succ, pow_succ]
  ring

/-- The extra square z² lets the induction consume the a² factor on the
previous gap before integration. -/
theorem integrated_gap {p q : Form ι Ω} (hp : Expanded P p) (hq : Expanded P q)
    (k : ℕ) {z : Form ι Ω} (hz : Expanded P z) :
    IntegralSOS P (fun v ω => (z v ω)^2 * gap (p v ω) (q v ω) k) := by
  induction k generalizing z with
  | zero =>
    have h0 := hz.sq.scale 0 le_rfl
    simpa [gap] using h0
  | succ k ih =>
    have h₁ := ih (hz.mul hp)
    have h₂ := ((hz.mul (hq.pow k)).mul ((hp.pow 2).sub (hq.pow 2))).sq.scale
      ((k:ℝ)+1) (by positivity)
    convert h₁.add h₂ using 1
    funext v ω
    simp only [gap_succ, mul_pow, ← pow_mul, Nat.mul_comm k 2]
    ring

theorem integrated_tangent {p q : Form ι Ω} (hp : Expanded P p) (hq : Expanded P q)
    (k : ℕ) :
    IntegralSOS P (fun v ω => (p v ω)^(2*(k+1)) - (q v ω)^(2*(k+1)) -
      (2*((k:ℝ)+1)) * ((q v ω)^(2*k+1) * (p v ω - q v ω))) := by
  have h₁ := integrated_gap hp hq k (Expanded.one (ι := ι) (P := P))
  have h₂ := ((hq.pow k).mul (hp.sub hq)).sq.scale ((k:ℝ)+1) (by positivity)
  convert h₁.add h₂ using 1
  funext v ω
  simp only [gap, mul_pow, ← pow_mul, Nat.mul_comm k 2]
  ring


/-- The independent-copy reduction, proved in the polynomial SOS order.
Only the copy needs to have mean zero. -/
theorem symmetrize {p q : Form ι Ω} (hp : Expanded P p) (hq : Expanded P q)
    (hcopy : ∀ v, IndepFun (p v) (q v) P)
    (hzero : ∀ v, (∫ ω, q v ω ∂P) = 0)
    (k : ℕ) (A B : MvPolynomial ι ℝ)
    (hA : ∀ v, eval v A = ∫ ω, (p v ω)^(2*(k+1)) ∂P)
    (hB : ∀ v, eval v B = ∫ ω, (p v ω - q v ω)^(2*(k+1)) ∂P) :
    SOS (B - A) := by
  obtain ⟨F,hF,he⟩ := integrated_tangent (hp.sub hq) hp k
  have h : B - A = F := by
    apply MvPolynomial.funext
    intro v
    rw [map_sub, hA, hB, (he v).2]
    simp only [sub_right_comm (p v _) (q v _) (p v _), sub_self, zero_sub]
    have hp' := (hp.pow (2*k+1)).integrable v
    have hq' := (hq.integrable v).neg
    have hprod : IndepFun (fun ω => (p v ω)^(2*k+1)) (fun ω => - q v ω) P :=
      (hcopy v).comp (measurable_id.pow_const _) measurable_neg
    have hi := ((hp.sub hq).pow (2*(k+1))).integrable v
    have hj := (hp.pow (2*(k+1))).integrable v
    have hz := hprod.integral_fun_mul_eq_mul_integral
      hp'.aestronglyMeasurable hq'.aestronglyMeasurable
    rw [integral_neg, hzero, neg_zero, mul_zero] at hz
    have hd : Integrable (fun ω => (p v ω - q v ω)^(2*(k+1)) - (p v ω)^(2*(k+1))) P :=
      hi.sub hj
    have hf : Integrable (fun ω => 2*((k:ℝ)+1) * ((p v ω)^(2*k+1) * -q v ω)) P :=
      (hprod.integrable_mul hp' hq').const_mul _
    rw [integral_sub hd hf,
      integral_const_mul, hz, mul_zero, sub_zero, integral_sub hi hj]
  exact h.symm ▸ hF

theorem moments_tensor [Fintype ι] {Y : Ω → V ι} (hy : ∀ i, AllMoments P (fun ω => Y ω i))
    (k : ℕ) (a : Fin k → ι) : AllMoments P (fun ω => tensorCoord (Y ω) k a) := by
  have aux (s : Finset (Fin k)) : AllMoments P (fun ω => ∏ i ∈ s, Y ω (a i)) := by
    induction s using Finset.induction_on with
    | empty => intro n; simp only [Finset.prod_empty, one_pow]; exact integrable_const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hy _).mul ih
  exact aux Finset.univ

/-- Exact identification of the directional moment with the polynomial used
in the population-to-empirical transfer. -/
theorem gram_direction [Fintype ι] (Y : Ω → V ι) (hy : ∀ i, AllMoments P (fun ω => Y ω i))
    (h : ℕ) (G : (Fin h → ι) → (Fin h → ι) → ℝ)
    (hg : ∀ a b, (∫ ω, outerTensor (Y ω) h a b ∂P) = G a b)
    (v : ι → ℝ) :
    eval v (gramForm (tensorPoly ι h) G) = ∫ ω, (eval v (direction (Y ω)))^(2*h) ∂P := by
  let f (a : Fin h → ι) (ω : Ω) := tensorCoord (Y ω) h a
  have hi (a b : Fin h → ι) : Integrable (fun ω => f a ω * f b ω) P :=
    ((moments_tensor hy h a).mul (moments_tensor hy h b)).integrable
  have hh := gram_integral f hi (fun i => eval v (tensorPoly ι h i))
  have he : ∀ i j, (∫ ω, f i ω * f j ω ∂P) = G i j := hg
  simp_rw [he] at hh
  simp only [Nat.mul_comm 2 h, pow_mul, ← map_pow (eval v) _ h, tensor_direction, map_sum, map_mul, eval_C,
    gramForm]
  exact hh.symm


section Rotation
variable [Fintype ι]

def centered (Q : Matrix ι ι ℝ) (x : V ι) := liftCov x - WarmStart.vec Q

def bilinear (H : ι → ι → ℝ) (u w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * u i * w j

omit [Fintype ι] in
theorem rotate_entry (x y : V ι) (i j : ι) :
    x i * x j - y i * y j = pair x (-y) i * pair x y j + pair x (-y) j * pair x y i := by
  have h : (Real.sqrt 2)⁻¹ ^ 2 = (1:ℝ)/2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  simp only [pair, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
  linear_combination -2*(x i*x j-y i*y j)*h

theorem rotate_difference (Q : Matrix ι ι ℝ) (x y : V ι) (v : ι × ι → ℝ) :
    eval v (direction (centered Q x)) - eval v (direction (centered Q y)) =
      bilinear (fun i j => v (i,j) + v (j,i)) (pair x (-y)) (pair x y) := by
  have he (z : V ι) : eval v (direction (centered Q z)) =
      ∑ i, ∑ j, (z i * z j - Q i j) * v (i,j) := by
    simp [direction, centered, liftCov, WarmStart.vec, Fintype.sum_prod_type]
  rw [he, he]
  unfold bilinear
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => v (j,i) * pair x (-y) i * pair x y j)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination v (i,j) * rotate_entry x y i j

theorem contract₁ (L : Matrix ι ι ℝ) (u c : ι → ℝ) :
    ∑ i, c i * (L.mulVec u i) = ∑ a, (∑ i, L i a * c i) * u a := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def pull (L : Matrix ι ι ℝ) (H : ι → ι → ℝ) (a b : ι) :=
  ∑ i, L i a * ∑ j, L j b * H i j

theorem transport (L : Matrix ι ι ℝ) (u w : ι → ℝ) (H : ι → ι → ℝ) :
    bilinear H (L.mulVec u) (L.mulVec w) = bilinear (pull L H) u w := by
  unfold bilinear
  calc
    _ = ∑ i, (∑ j, H i j * L.mulVec w j) * L.mulVec u i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b, (∑ i, (∑ j, L j b * H i j) * L.mulVec u i) * w b := by
      simp_rw [contract₁ L w]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [contract₁ L u]
      simp only [Finset.sum_mul, pull]
      rw [Finset.sum_comm]

def sym (i j : ι) : MvPolynomial (ι × ι) ℝ := X (i,j) + X (j,i)

theorem sym_sos :
    SOS (C (4:ℝ) * radiusPoly (ι × ι) - ∑ i : ι, ∑ j : ι, (sym i j)^2) := by
  have hh : SOS (∑ i : ι, ∑ j : ι, (X (i,j) - X (j,i) : MvPolynomial (ι × ι) ℝ)^2) :=
    SOS.sum _ fun _ => SOS.sum _ fun _ => SOS.sq _
  have he (i j : ι) : (X (i,j) - X (j,i) : MvPolynomial (ι × ι) ℝ)^2 =
      2*(X (i,j))^2 + 2*(X (j,i))^2 - (sym i j)^2 := by unfold sym; ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have hswap : (∑ i : ι, ∑ j : ι, (X (j,i) : MvPolynomial (ι × ι) ℝ)^2) =
      ∑ i : ι, ∑ j : ι, (X (i,j) : MvPolynomial (ι × ι) ℝ)^2 := Finset.sum_comm
  rw [hswap] at hh
  rw [radiusPoly, Fintype.sum_prod_type, map_ofNat]
  convert hh using 1
  ring

def transformed (L : Matrix ι ι ℝ) (i j : ι) : MvPolynomial (ι × ι) ℝ :=
  ∑ k, C (L k i) * ∑ l, C (L l j) * sym k l

theorem transformed_eval (L : Matrix ι ι ℝ) (v : ι × ι → ℝ) :
    (fun i j => eval v (transformed L i j)) = pull L (fun i j => v (i,j) + v (j,i)) := by
  funext i j
  simp [transformed, pull, sym, map_sum]

theorem transformed_bound [DecidableEq ι] (L : Matrix ι ι ℝ) {α β : ℝ}
    (hβ : 0 ≤ β) (hband : WellConditioned.InBand (L * L.transpose) α β) (h : ℕ) :
    SOS (C ((4*β^2)^h) * radiusPoly (ι × ι)^h - (∑ i, ∑ j, (transformed L i j)^2)^h) := by
  have h₁ := Radius.sandwich_contract L hβ hband (sym (ι := ι))
  have h₂ := (SOS.const (sq_nonneg β)).mul (sym_sos (ι := ι))
  have hr : SOS (radiusPoly (ι × ι)) := SOS.sum _ fun _ => SOS.sq _
  have hf : SOS (∑ i, ∑ j, (transformed L i j)^2) := SOS.sum _ fun _ => SOS.sum _ fun _ => SOS.sq _
  rw [map_pow, ← mul_pow]
  apply SOS.pow_sub ((SOS.const (by positivity)).mul hr) hf
  rw [map_mul]
  unfold transformed
  convert h₁.add h₂ using 1
  ring

end Rotation


section Certificate
variable [Fintype ι]

/-- Decoupled degree-two SOS hypercontractivity, the external input cited
in D.3. Its argument is an arbitrary polynomial coefficient array. The
output majorant uses the unweighted sum of squares of its coefficients. -/
def BilinearHC (P : Measure Ω) (U W : Ω → ι → ℝ) (h : ℕ) : Prop :=
  ∀ F : ι → ι → MvPolynomial (ι × ι) ℝ, ∃ B : MvPolynomial (ι × ι) ℝ,
    SOS (C ((2 * (h:ℝ))^(2*h)) * (∑ i, ∑ j, (F i j)^2)^h - B) ∧
    ∀ v, eval v B =
      ∫ ω, (bilinear (fun i j => eval v (F i j)) (U ω) (W ω))^(2*h) ∂P

omit [IsProbabilityMeasure P] in
theorem direction_zero {z : Ω → V ι}
    (hz : ∀ i, AllMoments P (fun ω => z ω i))
    (hzero : ∀ i, (∫ ω, z ω i ∂P) = 0) (v : ι → ℝ) :
    (∫ ω, eval v (direction (z ω)) ∂P) = 0 := by
  simp only [direction, map_sum, map_mul, eval_C, eval_X]
  rw [integral_finsetSum _ (fun i _ => (hz i).integrable.mul_const (v i))]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_mul_const, hzero, zero_mul]

/-- Claim D.3 for lifted covariance rows using the cited decoupled
hypercontractive inequality. L is any square factor, including a non-symmetric
one. All ordered test coordinates are admitted without imposing symmetry. -/
theorem quadratic_certificate [DecidableEq ι] (k : ℕ)
    (L Q : Matrix ι ι ℝ) (hQ : Q = L * L.transpose)
    {α β : ℝ} (hβ : 0 ≤ β) (hband : WellConditioned.InBand Q α β)
    (Y Z : Ω → V ι) (U W : Ω → ι → ℝ)
    (hu : ∀ ω, ⇑(pair (Y ω) (-Z ω)) = L.mulVec (U ω))
    (hw : ∀ ω, ⇑(pair (Y ω) (Z ω)) = L.mulVec (W ω))
    (hY : ∀ i, AllMoments P (fun ω => centered Q (Y ω) i))
    (hZ : ∀ i, AllMoments P (fun ω => centered Q (Z ω) i))
    (hcopy : IndepFun Y Z P)
    (hz : ∀ i, (∫ ω, centered Q (Z ω) i ∂P) = 0)
    (hc : BilinearHC P U W (k+1))
    (G : (Fin (k+1) → ι × ι) → (Fin (k+1) → ι × ι) → ℝ)
    (hg : ∀ a b, (∫ ω, outerTensor (centered Q (Y ω)) (k+1) a b ∂P) = G a b) :
    SOS (C ((4*β*((k:ℝ)+1))^(2*(k+1))) * radiusPoly (ι × ι)^(k+1) -
      gramForm (tensorPoly (ι × ι) (k+1)) G) := by
  obtain ⟨B,hB,hBe⟩ := hc (transformed L)
  have hdev : SOS (B - gramForm (tensorPoly (ι × ι) (k+1)) G) := by
    refine symmetrize (Expanded.directional _ hY) (Expanded.directional _ hZ)
      ?_ (direction_zero hZ hz) k _ _ (gram_direction _ hY _ _ hg) ?_
    · intro v
      have hm : Measurable (fun y : V ι => eval v (direction (centered Q y))) := by
        simp only [direction, map_sum, map_mul, eval_C, eval_X, centered, liftCov,
          PiLp.sub_apply]
        fun_prop
      exact hcopy.comp hm hm
    · intro v
      rw [hBe, transformed_eval]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        dsimp only
        rw [rotate_difference, hu, hw, transport]
  have hcontract := transformed_bound L hβ (hQ ▸ hband) (k+1)
  have hpow := (SOS.const (show 0 ≤ (2*((k+1:ℕ):ℝ))^(2*(k+1)) by positivity)).mul hcontract
  have hk : (4*β*((k:ℝ)+1))^(2*(k+1)) =
      (2*((k+1:ℕ):ℝ))^(2*(k+1)) * (4*β^2)^(k+1) := by
    rw [pow_mul, pow_mul (2 * _ : ℝ), ← mul_pow, Nat.cast_succ]
    ring
  rw [hk, map_mul]
  convert (hpow.add hB).add hdev using 1
  ring

end Certificate

end GMM.Quadratic

end

/-! ## AllGaussian -/
/-!
# Centering the quadratic Gaussian observations

The diagonal and off-diagonal second moments follow by polarization.
Products and translates of all-moment variables retain finite moments.
-/

noncomputable section
open MeasureTheory MvPolynomial
open scoped BigOperators

namespace GMM.WarmStart
open GaussianMoments GaussianEven Anchors Quadratic

variable {ι : Type*} [Fintype ι]

theorem transform_all_moments (M : Matrix ι ι ℝ) (i : ι) :
    AllMoments standardGaussian (fun ω => transform M ω i) :=
  linear_integrable_pow (M i)

/-- Subtracting any fixed matrix entry preserves finiteness of all powers.
No independence is needed for the two entries of a single observation. -/
theorem centered_all_moments (M Q : Matrix ι ι ℝ) (i : ι × ι) :
    AllMoments standardGaussian (fun ω => centered Q (transform M ω) i) := by
  have hp := (transform_all_moments M i.1).mul (transform_all_moments M i.2)
  intro k
  change Integrable (fun ω => (transform M ω i.1 * transform M ω i.2 - Q i.1 i.2)^k)
    standardGaussian
  simp only [sub_eq_add_neg, add_pow]
  refine integrable_finsetSum _ fun j _ => ?_
  exact ((hp j).mul_const ((-Q i.1 i.2)^(k-j))).mul_const _

theorem linear_product_mean (u v : ι → ℝ) :
    (∫ x, linear u x * linear v x ∂standardGaussian) = ∑ i, u i * v i := by
  have hs (a : ι → ℝ) : (∫ x, (linear a x)^2 ∂standardGaussian) = ∑ i, a i ^ 2 := by
    simpa [evenMoment] using linear_even a 1
  have he (x : ι → ℝ) : linear (u+v) x = linear u x + linear v x := by
    simp [linear, add_mul, Finset.sum_add_distrib]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  calc
    _ = ∫ x, ((linear (u+v) x)^2 - (linear u x)^2) - (linear v x)^2
          ∂standardGaussian := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [he]
      ring
    _ = _ := by
      have hi : Integrable (fun x => (linear (u+v) x)^2 - (linear u x)^2) standardGaussian :=
        (linear_integrable_pow (u+v) 2).sub (linear_integrable_pow u 2)
      rw [integral_sub hi
        (linear_integrable_pow v 2), integral_sub (linear_integrable_pow (u+v) 2)
        (linear_integrable_pow u 2), hs, hs, hs, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring

theorem centered_mean (M : Matrix ι ι ℝ) (i : ι × ι) :
    (∫ x, centered (M * M.transpose) (transform M x) i ∂standardGaussian) = 0 := by
  change (∫ x, linear (M i.1) x * linear (M i.2) x - (M * M.transpose) i.1 i.2
    ∂standardGaussian) = 0
  have hi := ((transform_all_moments M i.1).mul (transform_all_moments M i.2)).integrable
  rw [integral_sub (show Integrable (fun x => linear (M i.1) x * linear (M i.2) x)
    standardGaussian from hi) (integrable_const _), linear_product_mean, integral_const,
    probReal_univ, one_smul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sub_self]

theorem centered_direction_mean (M : Matrix ι ι ℝ) (v : ι × ι → ℝ) :
    (∫ x, eval v (direction (centered (M * M.transpose) (transform M x)))
      ∂standardGaussian) = 0 := by
  simp only [direction, map_sum, map_mul, eval_C, eval_X]
  rw [integral_finsetSum _ (fun i _ =>
    (centered_all_moments M (M * M.transpose) i).integrable.mul_const (v i))]
  simp only [integral_mul_const, centered_mean, zero_mul, Finset.sum_const_zero]

end GMM.WarmStart

end

/-! ## QuadraticGaussian -/
/-!
# Claim D.3, lifted covariance form for actual Gaussian draws
-/

noncomputable section
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators

namespace GMM.Quadratic
open GaussianMoments GaussianEven Anchors WarmStart

variable {ι : Type*} [Fintype ι]

/-- The uncentered Gaussian pair used by the decoupled inequality. -/
def KOTZ (ι : Type*) [Fintype ι] (h : ℕ) : Prop :=
  BilinearHC ((standardGaussian (ι := ι)).prod standardGaussian) Prod.snd Prod.fst h

def quadraticGram (L : Matrix ι ι ℝ) (h : ℕ) (a b : Fin h → ι × ι) : ℝ :=
  ∫ x, outerTensor (centered (L * L.transpose) (transform L x)) h a b ∂standardGaussian

abbrev PairSpace (ι : Type*) := (ι → ℝ) × (ι → ℝ)
abbrev pairLaw (ι : Type*) [Fintype ι] : Measure (PairSpace ι) :=
  standardGaussian.prod standardGaussian

def rot (z : PairSpace ι) : PairSpace ι :=
  ((Real.sqrt 2)⁻¹ • (z.1 - z.2), (Real.sqrt 2)⁻¹ • (z.1 + z.2))

theorem KOTZ.rotate {h : ℕ} (hc : KOTZ ι h) :
    BilinearHC (pairLaw ι) (fun z => (rot z).2) (fun z => (rot z).1) h := by
  intro F
  obtain ⟨B,hB,he⟩ := hc F
  refine ⟨B,hB,fun v => ?_⟩
  let f (z : PairSpace ι) := bilinear (fun i j => eval v (F i j)) z.2 z.1 ^ (2*h)
  have hr : Measurable (rot (ι := ι)) := by unfold rot; fun_prop
  have hm : Measurable f := by unfold f bilinear; fun_prop
  have hmap : (pairLaw ι).map rot = pairLaw ι := pair_rotation_law ι
  have hi := integral_map (μ := pairLaw ι) hr.aemeasurable hm.aestronglyMeasurable
  rw [hmap] at hi
  exact (he v).trans hi

theorem moments_preserved {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {R : Measure Ξ} {T : Ω → Ξ} (hT : MeasurePreserving T P R)
    {f : Ξ → ℝ} (hf : AllMoments R f) :
    AllMoments P (fun ω => f (T ω)) := by
  intro n
  exact (hT.integrable_comp (hf n).aestronglyMeasurable).mpr (hf n)

theorem integral_preserved {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {R : Measure Ξ} {T : Ω → Ξ} (hT : MeasurePreserving T P R)
    {f : Ξ → ℝ} (hf : Integrable f R) :
    (∫ ω, f (T ω) ∂P) = ∫ x, f x ∂R := by
  have hi : AEStronglyMeasurable f (P.map T) := by
    rw [hT.map_eq]
    exact hf.aestronglyMeasurable
  exact (integral_map hT.measurable.aemeasurable hi).symm.trans
    (by rw [hT.map_eq])

/-- A single Gaussian draw lifted to its outer product, with no remaining
symmetrization, independence, tensor mean or integrability hypotheses. -/
theorem gaussian_certificate [DecidableEq ι] (L : Matrix ι ι ℝ) {α β : ℝ}
    (hβ : 0 ≤ β) (hband : WellConditioned.InBand (L * L.transpose) α β) (h : ℕ)
    (hc : KOTZ ι h) :
    SOS (C ((4*β*(h:ℝ))^(2*h)) * radiusPoly (ι × ι)^h -
      gramForm (tensorPoly (ι × ι) h) (quadraticGram L h)) := by
  let Q := L * L.transpose
  have hh := centered_all_moments L Q
  cases h with
  | zero =>
    have he : gramForm (tensorPoly (ι × ι) 0) (quadraticGram L 0) = 1 := by
      apply MvPolynomial.funext
      intro v
      rw [gram_direction (fun x => centered Q (transform L x)) hh 0 (quadraticGram L 0) (fun _ _ => rfl)]
      simp
    rw [he]
    simpa using (SOS.const (ι := ι × ι) (le_refl (0 : ℝ)))
  | succ k =>
    rw [Nat.cast_succ]
    refine quadratic_certificate (P := pairLaw ι) k L Q rfl hβ hband
      (fun z => transform L z.1) (fun z => transform L z.2)
      (fun z => (rot z).2) (fun z => (rot z).1) ?_ ?_
      (fun i => moments_preserved measurePreserving_fst (hh i))
      (fun i => moments_preserved measurePreserving_snd (hh i))
      (indepFun_prod (transform_measurable L) (transform_measurable L)) ?_ hc.rotate _ ?_
    · intro z
      change ⇑(pair (transform L z.1) (-transform L z.2)) =
        L.mulVec ((Real.sqrt 2)⁻¹ • (z.1 + z.2))
      unfold pair transform
      rw [sub_neg_eq_add, Matrix.mulVec_smul, Matrix.mulVec_add]
      rfl
    · intro z
      rw [pair_transform]
      rfl
    · intro i
      exact (integral_preserved (measurePreserving_snd (μ := standardGaussian (ι := ι)))
        (hh i).integrable).trans (centered_mean L i)
    · intro i j
      have hi := (moments_tensor hh (k+1) i).mul (moments_tensor hh (k+1) j)
      exact integral_preserved measurePreserving_fst hi.integrable

end GMM.Quadratic

end

/-! ## Bilinear -/
/-!
# Bilinear Gaussian hypercontractivity in the polynomial SOS order

We integrate one of the independent Gaussians exactly. The Stein recurrence
for the remaining random squared norm has an SOS remainder by Lagrange's
identity. This proves the specific bilinear bound used in Claim D.3.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators
namespace GMM.Quadratic
open GaussianMoments GaussianEven Anchors GaussianStein

universe u
variable {Ω : Type*} {A : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem IntegralSOS.sum {J : Type*} (s : Finset J) (f : J → Form A Ω)
    (hf : ∀ i, IntegralSOS P (f i)) : IntegralSOS P (fun v ω => ∑ i ∈ s, f i v ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨0, by simpa using (SOS.const (ι := A) (le_refl (0 : ℝ))), fun _ => ?_⟩
    exact ⟨integrable_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem Expanded.fixed (p : MvPolynomial A ℝ) :
    Expanded P (fun v (_ : Ω) => eval v p) := by
  refine ⟨PUnit.{u+1}, inferInstance, fun _ _ => 1, fun _ => p, ?_, ?_⟩
  · intro _ _
    exact integrable_const _
  · intro _ _
    simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Coeff (ι : Type*) := ι → ι → MvPolynomial (ι × ι) ℝ
def coeffVal (F : Coeff ι) (v : ι × ι → ℝ) (i j : ι) := eval v (F i j)
def energy (F : Coeff ι) : MvPolynomial (ι × ι) ℝ := ∑ i, ∑ j, F i j ^ 2

omit [DecidableEq ι] in
theorem energy_sos (F : Coeff ι) : SOS (energy F) :=
  SOS.sum _ fun _ => SOS.sum _ fun _ => SOS.sq _

omit [DecidableEq ι] in
theorem energy_eval (F : Coeff ι) (v : ι × ι → ℝ) :
    eval v (energy F) = K (coeffVal F v) := by simp [energy, K, coeffVal, map_sum]

theorem coord_all (i : ι) : AllMoments standardGaussian (fun x : ι → ℝ => x i) := by
  intro n
  simpa [linear] using linear_integrable_pow (fun j => if j = i then (1:ℝ) else 0) n

theorem y_expanded (F : Coeff ι) (i : ι) :
    Expanded standardGaussian (fun v x => y (coeffVal F v) x i) := by
  refine ⟨ι, inferInstance, fun j x => x j, F i, coord_all, ?_⟩
  intro v x
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq ι] in
theorem lagrange (u v : ι → ℝ) :
    (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i)^2 =
      ∑ i, ∑ j, (1/2:ℝ) * (u i * v j - u j * v i)^2 := by
  have he (i j : ι) : (1/2:ℝ) * (u i * v j - u j * v i)^2 =
      1/2 * (u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2) -
        (u i * v i) * (u j * v j) := by ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

omit [DecidableEq ι] in
theorem remainder_id (F : ι → ι → ℝ) (x : ι → ℝ) :
    K F * S F x - T F x =
      ∑ j, ∑ i, ∑ a, (1/2:ℝ) * (F i j * y F x a - F a j * y F x i)^2 := by
  unfold K S T
  rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => lagrange (fun i => F i j) (y F x)

/-- A scalar inequality under the integral would be insufficient here.
The entire integrated remainder is decomposed into polynomial squares. -/
theorem remainder_sos (F : Coeff ι) (k : ℕ) {z : Form (ι × ι) (ι → ℝ)}
    (hz : Expanded standardGaussian z) :
    IntegralSOS standardGaussian (fun v x =>
      z v x ^ 2 * ((K (coeffVal F v) * S (coeffVal F v) x - T (coeffVal F v) x) *
        S (coeffVal F v) x ^ k)) := by
  induction k generalizing z with
  | zero =>
    simp only [pow_zero, mul_one, remainder_id, Finset.mul_sum]
    refine IntegralSOS.sum _ (fun j v x => ∑ i, ∑ a, z v x ^ 2 *
      ((1/2:ℝ) * (coeffVal F v i j * y (coeffVal F v) x a -
        coeffVal F v a j * y (coeffVal F v) x i)^2)) ?_
    intro j
    refine IntegralSOS.sum _ (fun i v x => ∑ a, z v x ^ 2 *
      ((1/2:ℝ) * (coeffVal F v i j * y (coeffVal F v) x a -
        coeffVal F v a j * y (coeffVal F v) x i)^2)) ?_
    intro i
    refine IntegralSOS.sum _ (fun a v x => z v x ^ 2 *
      ((1/2:ℝ) * (coeffVal F v i j * y (coeffVal F v) x a -
        coeffVal F v a j * y (coeffVal F v) x i)^2)) ?_
    intro a
    have he := ((Expanded.fixed (P := standardGaussian) (F i j)).mul (y_expanded F a)).sub
      ((Expanded.fixed (F a j)).mul (y_expanded F i))
    convert (hz.mul he).sq.scale (1/2) (by norm_num) using 1
    funext v x
    dsimp only [coeffVal]
    ring
  | succ k ih =>
    have hsum := IntegralSOS.sum Finset.univ
      (fun i v x => (z v x * y (coeffVal F v) x i)^2 *
        ((K (coeffVal F v) * S (coeffVal F v) x - T (coeffVal F v) x) *
          S (coeffVal F v) x ^ k)) (fun i => ih (hz.mul (y_expanded F i)))
    convert hsum using 1
    funext v x
    simp only [mul_pow]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    unfold S
    ring

/-- The recurrence uses the integrated remainder to control the next
population moment in the SOS order. -/
theorem norm_certificate (F : Coeff ι) (h : ℕ) :
    ∃ B : MvPolynomial (ι × ι) ℝ,
      SOS (C (evenMoment h) * energy F ^ h - B) ∧
      ∀ v, eval v B = ∫ x, S (coeffVal F v) x ^ h ∂standardGaussian := by
  cases h with
  | zero =>
    refine ⟨1, ?_, fun _ => by simp⟩
    simpa [evenMoment] using (SOS.const (ι := ι × ι) (le_refl (0 : ℝ)))
  | succ h =>
    induction h with
    | zero =>
      refine ⟨energy F, ?_, ?_⟩
      · simpa [evenMoment] using (SOS.const (ι := ι × ι) (le_refl (0 : ℝ)))
      · intro v
        simp only [energy_eval, Nat.zero_add, pow_one, base]
    | succ k ih =>
      obtain ⟨B,hB,he⟩ := ih
      obtain ⟨R,hR,hf⟩ := remainder_sos F k Expanded.one
      let c := 2*((k:ℝ)+1)
      have hc : 0 ≤ c := by unfold c; positivity
      refine ⟨C (c+1)*energy F*B - C c*R, ?_, ?_⟩
      · have h₁ := ((SOS.const (show 0 ≤ c+1 by positivity)).mul (energy_sos F)).mul hB
        have h₂ := (SOS.const hc).mul hR
        have hc' : evenMoment (k+1+1) = (c+1) * evenMoment (k+1) := by
          rw [evenMoment, Nat.cast_succ]
        rw [hc', map_mul, pow_succ (energy F) (k+1)]
        dsimp only [c] at h₁ h₂ ⊢
        convert h₁.add h₂ using 1
        ring
      · intro v
        have h₁ := (hf v).2
        have eq (x : ι → ℝ) :
            (K (coeffVal F v) * S (coeffVal F v) x - T (coeffVal F v) x) *
              S (coeffVal F v) x ^ k =
            K (coeffVal F v) * S (coeffVal F v) x ^ (k+1) -
              T (coeffVal F v) x * S (coeffVal F v) x ^ k := by ring
        simp only [one_pow, one_mul, eq] at h₁
        rw [integral_sub ((S_integrable (coeffVal F v) (k+1)).const_mul _)
          (T_integrable (coeffVal F v) k), integral_const_mul] at h₁
        rw [map_sub, map_mul, map_mul, map_mul, eval_C, eval_C, energy_eval, he, h₁,
          recurrence (coeffVal F v) k]
        unfold c
        ring

theorem bilinear_moment (F : ι → ι → ℝ) (h : ℕ) :
    (∫ z, bilinear F z.2 z.1 ^ (2*h) ∂pairLaw ι) =
      evenMoment h * ∫ x, S F x ^ h ∂standardGaussian := by
  have hp : Expanded (pairLaw ι) (fun (_ : ι × ι → ℝ) z => bilinear F z.2 z.1) := by
    refine ⟨ι × ι, inferInstance, fun t z => z.2 t.1 * z.1 t.2, fun t => C (F t.1 t.2),
      ?_, ?_⟩
    · intro t
      exact (moments_preserved measurePreserving_snd (coord_all t.1)).mul
        (moments_preserved measurePreserving_fst (coord_all t.2))
    · intro v z
      simp only [bilinear, Fintype.sum_prod_type, eval_C]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hI := (hp.pow (2*h)).integrable 0
  have hlin (x u : ι → ℝ) : bilinear F u x = linear (y F x) u := by
    unfold bilinear linear y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [integral_prod _ hI]
  simp_rw [hlin, linear_even]
  rw [integral_const_mul]
  rfl

/-- The degree-two bilinear consequence of KOTZ, proved without a
hypercontractivity assumption. -/
theorem bilinearHC (ι : Type*) [Fintype ι] [DecidableEq ι] (h : ℕ) : KOTZ ι h := by
  intro F
  obtain ⟨B,hB,he⟩ := norm_certificate F h
  refine ⟨C (evenMoment h) * B, ?_, ?_⟩
  · have hm : evenMoment h ^ 2 ≤ (2 * (h:ℝ)) ^ (2*h) := by
      rw [Nat.mul_comm 2 h, pow_mul]
      exact pow_le_pow_left₀ (evenMoment_nonneg h) (evenMoment_bound h) 2
    have h₁ := (SOS.const (evenMoment_nonneg h)).mul hB
    have h₂ := (SOS.const (sub_nonneg.mpr hm)).mul ((energy_sos F).pow h)
    simp only [map_sub, map_pow] at h₂ ⊢
    unfold energy at h₁ h₂
    convert h₁.add h₂ using 1
    ring
  · intro v
    rw [map_mul, eval_C, he]
    exact (bilinear_moment (coeffVal F v) h).symm

/-- The quadratic SOS certificate of Claim D.3 for all ordered matrix
coordinates. No moment or hypercontractivity hypotheses are required. -/
theorem claim_D3_quadratic (L : Matrix ι ι ℝ) {α β : ℝ} (hβ : 0 ≤ β)
    (hband : WellConditioned.InBand (L * L.transpose) α β) (h : ℕ) :
    SOS (C ((4*β*(h:ℝ))^(2*h)) * radiusPoly (ι × ι)^h -
      gramForm (tensorPoly (ι × ι) h) (quadraticGram L h)) :=
  gaussian_certificate L hβ hband h (bilinearHC ι h)

end GMM.Quadratic

namespace GMM.Anchors

/-- The inductive cone used throughout the decoder reduction is exactly
the cone of literal finite sums of polynomial squares. -/
theorem SOS.iff_finite_sum {τ : Type*} (p : MvPolynomial τ ℝ) :
    SOS p ↔ ∃ (I : Type) (_inst : Fintype I) (f : I → MvPolynomial τ ℝ),
      p = ∑ i : I, (f i)^2 := by
  constructor
  · intro hp
    induction hp with
    | sq q => exact ⟨Unit, inferInstance, fun _ => q, by simp⟩
    | @const c hc =>
      refine ⟨Unit, inferInstance, fun _ => C (Real.sqrt c), ?_⟩
      simp only [Fintype.sum_unique, ← map_pow, Real.sq_sqrt hc]
    | add _ _ ih ik =>
      obtain ⟨I,iI,f,hf⟩ := ih
      obtain ⟨J,iJ,g,hg⟩ := ik
      refine ⟨I ⊕ J, inferInstance, Sum.elim f g, ?_⟩
      simp [hf, hg, Fintype.sum_sum_type]
    | mul _ _ ih ik =>
      obtain ⟨I,iI,f,hf⟩ := ih
      obtain ⟨J,iJ,g,hg⟩ := ik
      refine ⟨I × J, inferInstance, fun t => f t.1 * g t.2, ?_⟩
      rw [hf, hg, Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum, mul_pow]
  · rintro ⟨I,iI,f,rfl⟩
    exact SOS.sum _ fun _ => SOS.sq _

end GMM.Anchors

end

/-! ## Specialization -/
/-! # Instantiating the empirical decoder premises from actual Gaussian laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
namespace GMM.WarmStart
open Anchors SampleSplit GaussianEven GaussianMoments WellConditioned

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m h : ℕ}

omit [Nonempty ι] [DecidableEq ι] in
theorem gaussian_row_measurable (x : Ω → ι → ℝ) (hx : Measurable x) :
    Measurable (fun ω => (WithLp.toLp 2 (x ω) : V ι)) := by
  have hm : Continuous (fun u : ι → ℝ => (WithLp.toLp 2 u : V ι)) :=
    by apply PiLp.continuous_toLp
  exact hm.measurable.comp hx

/-- Latent observations associated with one label. The observed batch need
only coincide with these clean Gaussian observations on that label's mask. -/
structure Column (P : Measure Ω) (A : White ι) (μ : ι → ℝ) (n : ℕ) where
  sample : Fin n → Ω → ι → ℝ
  meas : ∀ j, Measurable (sample j)
  law : ∀ j, P.map (sample j) = (AffineHermite.gaussianDensity A μ).toMeasure

namespace Column
variable {A : White ι} {μ : ι → ℝ}

def values (X : Column P A μ n) (ω : Ω) (a : Fin n) : V ι := WithLp.toLp 2 (X.sample a ω)

def outer (X Y : Column P A μ n) (ω : Ω) (a : Fin n) : V (ι × ι) :=
  liftCov (pair (X.values ω a) (Y.values ω a))

omit [DecidableEq ι] [Nonempty ι] [IsProbabilityMeasure P] in
theorem values_meas (X : Column P A μ n) : Measurable X.values :=
  Measurable.of_eval fun a => gaussian_row_measurable _ (X.meas a)

omit [DecidableEq ι] [Nonempty ι] [IsProbabilityMeasure P] in
theorem outer_meas (X Y : Column P A μ n) : Measurable (X.outer Y) :=
  Measurable.of_eval fun a => lifted_row_measurable _ _ (X.meas a) (Y.meas a)

omit [Nonempty ι] [IsProbabilityMeasure P] in
theorem centered (X : Column P A μ n) (a : Fin n) :
    (P.map X.values).map (fun z => z a - WithLp.toLp 2 μ) =
      standardGaussian.map (transform (whitening A.symm)) := by
  rw [centered_map _ _ X.values_meas]
  have hm : Measurable (fun y : ι → ℝ => (WithLp.toLp 2 y : V ι) - WithLp.toLp 2 μ) :=
    (gaussian_row_measurable _ measurable_id).sub measurable_const
  have hm' := Measure.map_map hm (X.meas a) (μ := P)
  rw [X.law] at hm'
  exact hm'.symm.trans (affine_centered_law A μ)

omit [Nonempty ι] in
theorem outer_law (X Y : Column P A μ n)
    (hind : ∀ a, IndepFun (X.sample a) (Y.sample a) P) (a : Fin n) :
    (P.map (X.outer Y)).map (fun z => z a - vec (WellConditioned.covariance A)) =
      standardGaussian.map (fun x => liftCov (transform (whitening A.symm) x) -
        vec (WellConditioned.covariance A)) := by
  rw [centered_map _ _ (X.outer_meas Y)]
  exact lifted_row_law A μ (X.sample a) (Y.sample a) (X.meas a) (Y.meas a)
    (X.law a) (Y.law a) (hind a)
end Column

/-- Independence of a latent clean matrix and its random selection mask.
The decoder cannot inspect either of them. -/
structure Selection {κ : Type*} [Fintype κ] (P : Measure Ω) (E : Fin n → Set Ω)
    (clean : Ω → Fin n → V κ) (f : ℝ) : Prop where
  measurable : ∀ a, MeasurableSet (E a)
  labels : iIndepFun (fun a => (E a).indicator (fun _ => (1:ℝ))) P
  mass : ∀ a, f ≤ P.real (E a)
  independent : IndepFun (fun ω a => (E a).indicator (fun _ => (1:ℝ)) ω) clean P
  rows : iIndepFun (fun a ω => clean ω a) P

namespace Plan
variable (p : Plan ι n m h) {A : White ι} {μ : ι → ℝ}
    (hband : InBand (WellConditioned.covariance A) p.α p.β)

include hband in
def meanPopulation (x : Ω → Fin n → V ι) (X : Column P A μ n)
    (E : Fin n → Set Ω) (he : Selection P E X.values p.w)
    (hmatch : ∀ ω a, ω ∈ E a → x ω a = X.values ω a) :
    Population P x (WithLp.toLp 2 μ) (mask E) p.config.B (2*p.config.a) h := by
  let u := inliersOfMask x (WithLp.toLp 2 μ) E (2*p.config.a) X.values X.values_meas
    he.measurable he.labels (fun a => by
      change 2*(2*(p.w/4)) ≤ _
      linarith [he.mass a]) he.independent he.rows hmatch
  let L := whitening A.symm
  have hs : InBand (L*L.transpose) p.α p.β := hband
  have hb := p.βpos
  have hh := p.hpos
  exact u.population (transform L) (gaussian_transform_measurable L) X.centered
    (gaussian_raw_mean L hs p.hα p.hβ hh)
    (p.count_budget (by change p.w^2/2 ≤ 2*(p.w/4); linarith [p.small]))
    (by positivity : 0 < (2*(h:ℝ)*p.β)^h) (by positivity)
    (linear_gaussian_certificate L hb.le hs hh) p.mean_slack p.mean_budget

include hband in
def matrixPopulation (x : Ω → Fin n → V (ι × ι)) (X Y : Column P A μ n)
    (E : Fin n → Set Ω) (he : Selection P E (X.outer Y) (p.w^2))
    (hmatch : ∀ ω a, ω ∈ E a → x ω a = X.outer Y ω a)
    (hind : ∀ a, IndepFun (X.sample a) (Y.sample a) P)
    (hC : 4 ≤ p.C) :
    Population P x (vec (WellConditioned.covariance A)) (mask E) p.config.D p.config.c h := by
  let u := inliersOfMask x (vec (WellConditioned.covariance A)) E p.config.c
    (X.outer Y) (X.outer_meas Y) he.measurable he.labels
    (fun a => by change 2*(p.w^2/2) ≤ _; linarith [he.mass a])
    he.independent he.rows hmatch
  let L := whitening A.symm
  have hs : InBand (L*L.transpose) p.α p.β := hband
  have hb := p.βpos
  have hh := p.hpos
  have hp := p.cpos
  have hg : Measurable (fun x => liftCov (transform L x) - vec (L*L.transpose)) := by
    have ht : Measurable (liftCov (ι := ι)) := by
      have ht' : Continuous (fun y : ι × ι → ℝ => (WithLp.toLp 2 y : V (ι × ι))) :=
        by apply PiLp.continuous_toLp
      apply ht'.measurable.comp
      apply Measurable.of_eval
      intro i
      fun_prop
    exact (ht.comp (gaussian_transform_measurable L)).sub measurable_const
  have hle : (4*p.β*(h:ℝ))^(2*h) + (p.C*p.β*h)^(2*h) ≤ p.config.D^(2*h) := by
    refine (add_le_add_left ?_ _).trans p.cov_slack
    gcongr
  exact u.population _ hg (X.outer_law Y hind) (gaussian_raw_covariance L hs p.hα p.hβ hh)
    (p.count_budget le_rfl) (by positivity : 0 < (p.C*p.β*h)^(2*h)) (by positivity)
    (Quadratic.claim_D3_quadratic L hb.le hs h) hle p.covariance_budget

end Plan
end GMM.WarmStart

end

/-! ## Selection -/
/-! # From independent latent columns to the inlier selection hypotheses -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace GMM.WarmStart
open Anchors SampleSplit

variable {Ω D L ι : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace L]
  [Fintype ι] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure L} {σ : Measure D} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

theorem selection_from_arrays
    (F : Ω → (Fin n → L) × (Fin n → D))
    (hF : MeasurePreserving F P ((IID.iid n ρ).prod (IID.iid n σ)))
    (A : Set L) (hA : MeasurableSet A)
    (g : D → V ι) (hg : Measurable g) {f : ℝ} (hf : f ≤ ρ.real A) :
    Selection P (fun a => {ω | (F ω).1 a ∈ A}) (fun ω a => g ((F ω).2 a)) f := by
  have hL : MeasurePreserving (fun ω => (F ω).1) P (IID.iid n ρ) :=
    measurePreserving_fst.comp hF
  have hD : MeasurePreserving (fun ω => (F ω).2) P (IID.iid n σ) :=
    measurePreserving_snd.comp hF
  have hrow (a : Fin n) : MeasurePreserving (fun ω => (F ω).1 a) P ρ :=
    (measurePreserving_eval (fun _ : Fin n => ρ) a).comp hL
  let φ := A.indicator (fun _ => (1:ℝ))
  have hφ : Measurable φ := measurable_const.indicator hA
  have he : (fun a : Fin n => {ω | (F ω).1 a ∈ A}.indicator (fun _ => (1:ℝ))) =
      (fun a ω => φ ((F ω).1 a)) := by
    funext a ω
    by_cases hh : (F ω).1 a ∈ A <;> simp [φ,hh]
  constructor
  · exact fun a => (hrow a).measurable hA
  · rw [he]
    exact (IID.coordinates hL).comp (fun _ => φ) (fun _ => hφ)
  · exact fun a => hf.trans_eq ((hrow a).measureReal_preimage hA.nullMeasurableSet).symm
  · have hla : Measurable (fun l : Fin n → L => fun a => φ (l a)) :=
      Measurable.of_eval fun a => hφ.comp (measurable_pi_apply a)
    have hda : Measurable (fun d : Fin n → D => fun a => g (d a)) :=
      Measurable.of_eval fun a => hg.comp (measurable_pi_apply a)
    have he' : (fun ω a => ({u | (F u).1 a ∈ A} : Set Ω).indicator (fun _ => (1:ℝ)) ω) =
        (fun ω a => φ ((F ω).1 a)) := by
      funext ω a
      exact congrFun (congrFun he a) ω
    rw [he']
    exact (IID.pair hF).comp hla hda
  · exact (IID.coordinates hD).comp (fun _ => g) (fun _ => hg)

end GMM.WarmStart

end

/-! ## LatentMean -/
/-!
# Selection from the actual latent mixture law

A batch consists of independent rows. Each row carries a random label and
a clean sample from each component. The public observation uses only the
indicated sample. Sorting all latent variables into two arrays establishes
independence of the selection mask and the entire clean matrix.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace GMM.LatentMean
open WarmStart Anchors SampleSplit IID

theorem split {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (ρ : Measure X) (σ : Measure Y) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    MeasurePreserving (fun u : Fin n → X × Y => (fun a => (u a).1, fun a => (u a).2))
      (iid n (ρ.prod σ)) ((iid n ρ).prod (iid n σ)) :=
  measurePreserving_arrowProdEquivProdArrow X Y (Fin n) (fun _ => ρ) (fun _ => σ)

variable {Ω I ι : Type*} {n : ℕ}

def event (U : Ω → IKReduction.Batch I ι n) (i : I) (a : Fin n) : Set Ω :=
  {ω | (U ω a).1 = i}

def seen (s : IKReduction.Batch I ι n) (a : Fin n) : V ι :=
  WithLp.toLp 2 ((s a).2 (s a).1)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype ι]

theorem seen_measurable : Measurable (seen (I := I) (ι := ι) (n := n)) :=
  Measurable.of_eval fun a => gaussian_row_measurable _
    (IKReduction.selectRow_measurable.comp (measurable_pi_apply a))

variable (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ) (U : Ω → IKReduction.Batch I ι n)
    (hU : MeasurePreserving U P (iid n (latentRow w A μ))) (i : I)

include hw hsum hU in
def column : Column P (A i) (μ i) n := by
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  have hr (a : Fin n) : MeasurePreserving (fun ω => U ω a) P (latentRow w A μ) :=
    (measurePreserving_eval (fun _ : Fin n => latentRow w A μ) a).comp hU
  exact ⟨(fun a ω => (U ω a).2 i),
    (fun a => (measurable_pi_apply i).comp (hr a).measurable.snd),
    fun a => (row_facts w hw hsum A μ (hr a) i).2.1⟩

theorem selection {wmin : ℝ} (hlower : wmin ≤ w i) :
    Selection P (event U i) (column w hw hsum A μ U hU i).values wmin := by
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  let F := fun ω => ((fun a => (U ω a).1), (fun a => (U ω a).2))
  have hF : MeasurePreserving F P ((iid n (labels w)).prod (iid n (components A μ))) :=
    (split n (labels w) (components A μ)).comp hU
  exact selection_from_arrays F hF {i} (measurableSet_singleton i)
    (fun z => WithLp.toLp 2 (z i)) (gaussian_row_measurable _ (measurable_pi_apply i))
    (hlower.trans_eq (labels_mass w hw i).symm)

theorem match_row (ω : Ω) (a : Fin n) (ha : ω ∈ event U i a) :
    seen (U ω) a = (column w hw hsum A μ U hU i).values ω a := by
  change (U ω a).1 = i at ha
  unfold seen
  rw [ha]
  rfl

end GMM.LatentMean

end

/-! ## LatentPairs -/
/-!
# The two-column experiment for the covariance decoder

Two independent arrays of latent rows are rearranged into the array of
label pairs and the array of Gaussian pairs. The resulting product law
allows the selection lemma to apply to the nonlinear matrix lift.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
namespace GMM.LatentPairs
open IID SampleSplit WarmStart Anchors
open scoped BigOperators

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

theorem regroup (ρ : Measure X) (σ : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    MeasurePreserving (fun z : (X × Y) × (X × Y) =>
      ((z.1.1,z.2.1), (z.1.2,z.2.2)))
      ((ρ.prod σ).prod (ρ.prod σ)) ((ρ.prod ρ).prod (σ.prod σ)) := by
  have h₁ := measurePreserving_prodAssoc ρ σ (ρ.prod σ)
  have h₂ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc σ ρ σ)
  have h₃ := (Measure.measurePreserving_swap (μ := σ) (ν := ρ)).prod
    (MeasurePreserving.id σ)
  have h₄ := measurePreserving_prodAssoc ρ σ σ
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc ρ ρ (σ.prod σ))
  exact h₅.comp (((MeasurePreserving.id ρ).prod (h₄.comp (h₃.comp h₂))).comp h₁)

theorem zip_law (n : ℕ) (ρ : Measure X) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : (Fin n → X) × (Fin n → X) => fun a => (z.1 a,z.2 a))
      ((iid n ρ).prod (iid n ρ)) (iid n (ρ.prod ρ)) := by
  let f := fun z : (Fin n → X) × (Fin n → X) => fun a => (z.1 a,z.2 a)
  have hm : Measurable f := Measurable.of_eval fun a =>
    ((measurable_pi_apply a).comp measurable_fst).prodMk
      ((measurable_pi_apply a).comp measurable_snd)
  have hs := LatentMean.split n ρ ρ
  refine ⟨hm, ?_⟩
  change ((iid n ρ).prod (iid n ρ)).map f = _
  rw [← hs.map_eq, Measure.map_map hm hs.measurable]
  change (iid n (ρ.prod ρ)).map id = _
  exact Measure.map_id

theorem pair_arrays (ρ : Measure X) (σ : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (U V : Ω → Fin n → X × Y) (hU : MeasurePreserving U P (iid n (ρ.prod σ)))
    (hV : MeasurePreserving V P (iid n (ρ.prod σ))) (hUV : IndepFun U V P) :
    MeasurePreserving (fun ω => ((fun a => ((U ω a).1, (V ω a).1)),
      (fun a => ((U ω a).2, (V ω a).2)))) P
      ((iid n (ρ.prod ρ)).prod (iid n (σ.prod σ))) := by
  have h : MeasurePreserving (fun ω => (U ω,V ω)) P
      ((iid n (ρ.prod σ)).prod (iid n (ρ.prod σ))) := by
    refine ⟨hU.measurable.prodMk hV.measurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU.measurable.aemeasurable
      hV.measurable.aemeasurable).mp hUV, hU.map_eq, hV.map_eq]
  have hs := LatentMean.split n ρ σ
  have ht := (regroup (iid n ρ) (iid n σ)).comp ((hs.prod hs).comp h)
  exact ((zip_law n ρ).prod (zip_law n σ)).comp ht

variable {I ι : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype ι]

def event (U V : Ω → IKReduction.Batch I ι n) (i : I) (a : Fin n) : Set Ω :=
  LatentMean.event U i a ∩ LatentMean.event V i a

variable (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)
    (U V : Ω → IKReduction.Batch I ι n)
    (hU : MeasurePreserving U P (iid n (latentRow w A μ)))
    (hV : MeasurePreserving V P (iid n (latentRow w A μ)))
    (hUV : IndepFun U V P)

include hUV in
theorem independent (i : I) (a : Fin n) :
    IndepFun ((LatentMean.column w hw hsum A μ U hU i).sample a)
      ((LatentMean.column w hw hsum A μ V hV i).sample a) P := by
  have hm : Measurable (fun z : IKReduction.Batch I ι n => (z a).2 i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply a).snd
  exact hUV.comp hm hm

include hUV in
theorem selection (i : I) {wmin : ℝ} (hmin : 0 < wmin) (hlower : wmin ≤ w i) :
    Selection P (event U V i)
      ((LatentMean.column w hw hsum A μ U hU i).outer
        (LatentMean.column w hw hsum A μ V hV i)) (wmin^2) := by
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  have hf := pair_arrays (labels w) (components A μ) U V hU hV hUV
  let g := fun z : (I → ι → ℝ) × (I → ι → ℝ) =>
    liftCov (Anchors.pair (WithLp.toLp 2 (z.1 i)) (WithLp.toLp 2 (z.2 i)))
  have hg : Measurable g :=
    lifted_row_measurable _ _ ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)
  have hm : wmin^2 ≤ ((labels w).prod (labels w)).real
      (({i} : Set I) ×ˢ ({i} : Set I)) := by
    rw [measureReal_prod_prod, labels_mass w hw i, ← sq]
    exact pow_le_pow_left₀ hmin.le hlower 2
  exact selection_from_arrays _ hf _
    ((measurableSet_singleton i).prod (measurableSet_singleton i)) g hg hm

theorem match_row (i : I) (ω : Ω) (a : Fin n) (ha : ω ∈ event U V i a) :
    liftCov (Anchors.pair (LatentMean.seen (U ω) a) (LatentMean.seen (V ω) a)) =
      ((LatentMean.column w hw hsum A μ U hU i).outer
        (LatentMean.column w hw hsum A μ V hV i)) ω a := by
  rw [LatentMean.match_row w hw hsum A μ U hU i ω a ha.1,
      LatentMean.match_row w hw hsum A μ V hV i ω a ha.2]
  rfl

end GMM.LatentPairs

end

/-! ## EndToEnd -/
/-!
# Theorem 1.5 on the product of observable mixture samples

Each block uses three independent batches and a sequence of uniformly
chosen indices. The latent rows serve only to analyze this experiment.
The returned density, its reference list and its fitting procedure read
only the three unlabeled arrays, the indices and fresh mixture samples.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace GMM.WellIID
open SampleSplit WarmStart IID

variable {ι I X Y : Type*} {n m l h : ℕ}

abbrev Three (D : Type*) := D × D × D
abbrev Draw (n m : ℕ) := Fin m → Fin n
abbrev Trial (D : Type*) (n m : ℕ) := Three (Fin n → D) × Draw n m
abbrev Visible (ι : Type*) (n m : ℕ) := Trial (ι → ℝ) n m
abbrev Latent (I ι : Type*) (n m : ℕ) := Trial (IKReduction.Row I ι) n m

def process (z : Visible ι n m) : Batch n m ι :=
  ⟨fun j => WithLp.toLp 2 (z.1.1 j), fun j => WithLp.toLp 2 (z.1.2.1 j),
   fun j => WithLp.toLp 2 (z.1.2.2 j), z.2⟩

def reveal (z : Latent I ι n m) : Visible ι n m :=
  ((IKReduction.observations z.1.1, IKReduction.observations z.1.2.1,
    IKReduction.observations z.1.2.2), z.2)

def coins (n m : ℕ) : Measure (Draw n m) :=
  labels (fun _ => 1/(n:ℝ)^m)

instance (n m : ℕ) [NeZero n] : IsProbabilityMeasure (coins n m) := by
  apply labels_probability _ (fun _ => by positivity)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  rw [← mul_div_assoc, mul_one, div_self (pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne n)))]

theorem coins_mass (a : Draw n m) :
    (coins n m).real {a} = 1 / (n:ℝ)^m :=
  labels_mass _ (fun _ => by positivity) a

abbrev trialLaw [MeasurableSpace X] (n m : ℕ) (μ : Measure X) : Measure (Trial X n m) :=
  ((iid n μ).prod ((iid n μ).prod (iid n μ))).prod (coins n m)

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NeZero n] [NeZero l]

def build (r : Settings n m h ι) (z : Fin l → Visible ι n m) :
    Fin l × Slots r → Reference ι :=
  fun j => block r (process (z j.1)) j.2

/-- Standard measurability condition on an implementation of the decoded,
padded lists. The event tested by the learner is proved measurable separately. -/
structure Regular (r : Settings n m h ι) : Prop where
  matrix : ∀ j i k, Measurable (fun z : Visible ι n m =>
    LinearMap.toMatrix' (block r (process z) j).1.toLinearMap i k)
  mean : ∀ j i, Measurable (fun z : Visible ι n m => (block r (process z) j).2 i)

variable (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)

omit [DecidableEq ι] [Nonempty ι] [Nonempty I] [NeZero n] in
theorem reveal_preserves :
    MeasurePreserving (reveal (n := n) (m := m))
      (trialLaw n m (latentRow w A μ))
      (trialLaw n m (GaussianLearner.targetDensity w hw hsum A μ).toMeasure) := by
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  have hr := map_rows (visible_row w hw hsum A μ) n
  exact (hr.prod (hr.prod hr)).prod (MeasurePreserving.id _)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2400000 in
/-- Reduction of an arbitrary well-conditioned GMM with weights at least
p.w. Both KS contracts are used at the unit scale. All other estimates of
moments and all sample events are derived from the actual product laws. -/
theorem fit (p : Plan ι n m h) (hC : 4 ≤ p.C)
    (hmin : ∀ i, p.w ≤ w i)
    (hband : ∀ i, WellConditioned.InBand (WellConditioned.covariance (A i)) p.α p.β)
    (hreg : Regular p.config)
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    let q := GaussianLearner.targetDensity w hw hsum A μ
    let r := p.config
    let b := repeats p.w δ
    let D := WellConditioned.degree ε (r.β/r.α) r.H
    let s := GaussianLearner.sampleCount (J := Fin b × Slots r) (ι := ι) D ε (δ/2)
    let train := iid b (trialLaw n m q.toMeasure)
    let fresh := iid s q.toMeasure
    (train.prod fresh).real (failureEvent q (build (l := b) r) D ε hε hε1
      (fun i : Fin s => fun z : Fin s → ι → ℝ => z i)) ≤ δ := by
  intro q r b D s train fresh
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  let ρ := latentRow w A μ
  let ν := iid n ρ
  let B := trialLaw n m ρ
  let P := iid b B
  let Ω := Fin b → Latent I ι n m
  let T := fun (t : Fin b) (z : Ω) => z t
  let Y := fun (t : Fin b) (z : Ω) => process (reveal (T t z))
  let U := fun (t : Fin b) (z : Ω) => (T t z).1.1
  let V := fun (t : Fin b) (z : Ω) => (T t z).1.2.1
  let W := fun (t : Fin b) (z : Ω) => (T t z).1.2.2
  let J := fun (t : Fin b) (z : Ω) => (T t z).2
  let S := fun i t => mask (LatentMean.event (U t) i)
  let R := fun i t => mask (LatentPairs.event (V t) (W t) i)
  let X := fun (i : Fin s) (z : Fin s → ι → ℝ) => z i
  have hT (t : Fin b) : MeasurePreserving (T t) P B :=
    measurePreserving_eval (fun _ : Fin b => B) t
  have hU (t : Fin b) : MeasurePreserving (U t) P ν :=
    measurePreserving_fst.comp (measurePreserving_fst.comp (hT t))
  have hVW (t : Fin b) : MeasurePreserving (fun z => (V t z,W t z)) P (ν.prod ν) :=
    measurePreserving_snd.comp (measurePreserving_fst.comp (hT t))
  have hV (t : Fin b) : MeasurePreserving (V t) P ν := measurePreserving_fst.comp (hVW t)
  have hW (t : Fin b) : MeasurePreserving (W t) P ν := measurePreserving_snd.comp (hVW t)
  have hJ (t : Fin b) : MeasurePreserving (J t) P (coins n m) :=
    measurePreserving_snd.comp (hT t)
  have hVW' (t : Fin b) : IndepFun (V t) (W t) P := IID.pair (hVW t)
  have hrev : MeasurePreserving reveal B (trialLaw n m q.toMeasure) :=
    reveal_preserves w hw hsum A μ
  have hm (t : Fin b) : Measurable (fun z => reveal (T t z)) :=
    hrev.measurable.comp (hT t).measurable
  have hxs (t : Fin b) : Measurable (fun z => (Y t z).x) :=
    LatentMean.seen_measurable.comp (hU t).measurable
  have hsm (i : I) (t : Fin b) : Measurable (S i t) :=
    mask_measurable _ (LatentMean.selection w hw hsum A μ (U t) (hU t) i (hmin i)).measurable
  have hf : (P.prod fresh).real (failureEvent q (references r Y) D ε hε hε1 X) ≤ δ := by
    refine fit_from_population (P := P) (Q := fresh) r w hw hsum A μ ε δ hε hε1 hδ Y S R
      hband p.radius_bound ?_ ?_ ?_ ?_ ?_ p.anchors_bound ?_
      (repeats_enough w hsum p.hw hδ hmin) X (coordinates (MeasurePreserving.id fresh))
      (fun i => measurable_pi_apply i)
      (fun i => (measurePreserving_eval (fun _ : Fin s => q.toMeasure) i).map_eq)
      (fun j i k => (hreg.matrix j.2 i k).comp (hm j.1))
      (fun j i => (hreg.mean j.2 i).comp (hm j.1))
    · intro i t
      exact p.meanPopulation (hband i) (fun z => (Y t z).x)
        (LatentMean.column w hw hsum A μ (U t) (hU t) i) _
        (LatentMean.selection w hw hsum A μ (U t) (hU t) i (hmin i))
        (LatentMean.match_row w hw hsum A μ (U t) (hU t) i)
    · intro i t
      exact p.matrixPopulation (hband i) (fun z => lifted (Y t z))
        (LatentMean.column w hw hsum A μ (V t) (hV t) i)
        (LatentMean.column w hw hsum A μ (W t) (hW t) i) _
        (LatentPairs.selection w hw hsum A μ (V t) (W t) (hV t) (hW t) (hVW' t) i p.hw (hmin i))
        (LatentPairs.match_row w hw hsum A μ (V t) (W t) (hV t) (hW t) i)
        (LatentPairs.independent w hw hsum A μ (V t) (W t) (hV t) (hW t) (hVW' t) i) hC
    · intro i t
      exact near_measurable _ _ _ _ (fun a => (measurable_pi_apply a).comp (hxs t))
        (fun g => hsm i t (measurableSet_singleton g))
    · intro i t
      apply near_independent _ _ _ _ _ (hxs t) (hsm i t) (hJ t).measurable
      let f := fun a : Three (IKReduction.Batch I ι n) =>
        (LatentMean.seen a.1, mask (LatentMean.event Prod.fst i) a)
      have hmask : Measurable (mask (LatentMean.event
          (Prod.fst : Three (IKReduction.Batch I ι n) → _) i)) := by
        apply mask_measurable
        intro j
        exact ((measurable_pi_apply j).comp measurable_fst).fst (measurableSet_singleton i)
      have hfun : Measurable f :=
        (LatentMean.seen_measurable.comp measurable_fst).prodMk hmask
      exact (IID.pair (hT t)).comp hfun measurable_id
    · intro t u
      exact ((hJ t).measureReal_preimage (measurableSet_singleton u).nullMeasurableSet).trans
        (coins_mass u)
    · intro i
      exact WarmMeasurable.independent r (A i) (μ i) T (fun z => process (reveal z))
        (coordinates (MeasurePreserving.id P))
        (fun j i k => (hreg.matrix j i k).comp hrev.measurable)
        (fun j i => (hreg.mean j i).comp hrev.measurable)
  have hfail : MeasurableSet (failureEvent q (build (l := b) r) D ε hε hε1 X) :=
    MeasurableFit.gaussian_failureEvent_measurable w hw hsum A μ
      (build (l := b) r) D ε hε hε1 X
      (fun j i k => (hreg.matrix j.2 i k).comp (measurable_pi_apply j.1))
      (fun j i => (hreg.mean j.2 i).comp (measurable_pi_apply j.1)) (fun i => measurable_pi_apply i)
  have hmstage := (map_rows hrev b).prod (MeasurePreserving.id fresh)
  exact (hmstage.measureReal_preimage hfail.nullMeasurableSet).symm.trans_le hf

end GMM.WellIID

end

/-! ## Universal -/
/-!
# A target-independent black-box formulation of Proposition C.2

The contract permits an arbitrary joint law of clean points and corruption
randomness. It only constrains the marginal joint law of the clean points
and the maximum number of replacements. The algorithm's seed is independent.
Neither the target mixture nor the requested confidence appears in the contract.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
namespace GMM.IID
open IKReduction SampleSplit MainResults General

variable {Ω D ι Seed J : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Seed] {m : ℕ}

/-- Proposition C.2 at a specified sample size. The domain D carries arbitrary
latent randomness accessible to the corruption. Only the corrupted array and
the independently drawn seed are passed to the decoder. -/
def DecoderAt (D : Type*) [MeasurableSpace D] (σ : Measure Seed)
    (decode : Decoder Seed J ι m) (a Δ : ℝ) : Prop :=
  ∀ (W : White ι) (b : ι → ℝ) (ρ : Measure D), IsProbabilityMeasure ρ →
    ∀ clean y : D → Fin m → ι → ℝ, Measurable clean → Measurable y →
    ρ.map clean = iid m (AffineHermite.gaussianDensity W b).toMeasure →
    (∀ d, ((Finset.univ.filter fun j => y d j ≠ clean d j).card : ℝ) ≤ (1-a)*m) →
    (ρ.prod σ).real {z | ¬ ∃ j, IK W b Δ (decode z.2 (y z.1) j)} ≤ 1/100

theorem DecoderAt.strong {σ : Measure Seed} [IsProbabilityMeasure σ]
    {decode : Decoder Seed J ι m} {a Δ : ℝ} (h : DecoderAt D σ decode a Δ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    Strong P σ decode D a Δ := by
  intro W b data seed clean hd hs hc hi hl hcoin hseed y hy hbudget
  let ρ := P.map data
  let z := fun ω => (data ω,seed ω)
  let S := {u : D × Seed | ¬∃ j, IK W b Δ (decode u.2 (y u.1) j)}
  let hρ : IsProbabilityMeasure ρ :=
    ⟨by unfold ρ; rw [Measure.map_apply hd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod : MeasurePreserving z P (ρ.prod σ) := by
    refine ⟨hd.prodMk hs, ?_⟩
    have he := (indepFun_iff_map_prod_eq_prod_map_map hd.aemeasurable hs.aemeasurable).mp hcoin
    rw [hseed] at he
    exact he
  have hclean : ρ.map clean = iid m (AffineHermite.gaussianDensity W b).toMeasure := by
    rw [show ρ = P.map data from rfl, Measure.map_map hc hd]
    have he := (iIndepFun_iff_map_fun_eq_pi_map
      (fun j => ((measurable_pi_apply j).comp (hc.comp hd)).aemeasurable)).mp hi
    refine he.trans ?_
    unfold iid
    congr 1
    funext j
    exact hl j
  have hsub : z ⁻¹' S ⊆ z ⁻¹' toMeasurable (ρ.prod σ) S :=
    fun _ hw => subset_toMeasurable _ _ hw
  refine (measureReal_mono hsub).trans ?_
  rw [hprod.measureReal_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
    measureReal_def, measure_toMeasurable]
  exact h W b ρ hρ clean y hc hy hclean hbudget

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Nonempty I] [Fintype J] [Nonempty J] [DecidableEq J]

set_option maxHeartbeats 1200000 in
/-- The ordinary IID statement with the decoder as a target-independent input. -/

theorem fit_from_decoder (hm : 0 < m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (u : I → ι → ℝ)
    (wmin Δ ε δ : ℝ) (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i)
    (hΔ : 1 ≤ Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (decode : Decoder Seed J ι m) (σ : Measure Seed) [IsProbabilityMeasure σ]
    (hstrong : DecoderAt (Batch I ι m) σ decode (wmin/2) Δ)
    (hB : ∀ j i k, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      LinearMap.toMatrix' (decode z.2 z.1 j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      (decode z.2 z.1 j).2 i))
    (hmass : 2 * Real.log 200 / wmin^2 ≤ m) :
    let p := GaussianLearner.targetDensity w hw hsum A u
    let b := blocks wmin δ
    let D := GaussianLearner.degree ε Δ
    let n := GaussianLearner.sampleCount (J := Fin b × J) (ι := ι) D ε (δ/2)
    let train := iid b ((iid m p.toMeasure).prod σ)
    let fresh := iid n p.toMeasure
    (train.prod fresh).real (failureEvent p (build (s := b) decode) D ε hε hε1
      (fun i : Fin n => fun z : Fin n → ι → ℝ => z i)) ≤ δ := by
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  exact fit hm w hw hsum A u wmin Δ ε δ hmin hlower hΔ hε hε1 hδ decode σ
    (hstrong.strong (source (blocks wmin δ) m w A u σ)) hB hn hmass

end GMM.IID

end

/-! ## FirstAccepted -/
/-!
# The law of the value returned by repeated rejection sampling

A trial in D contains both the proposal and the acceptance randomness.
Independence is across the full trials. The test and proposal within a
single trial may be dependent. We prove the probability of each marked
first-success event and then sum over the stopping index.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace GMM.FirstAccepted
open RejectionProcess

variable {Ω D X : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P]

def success (Y : ℕ → Ω → D) (A : Set D) (n : ℕ) : Set Ω := Y n ⁻¹' A

def sample (Y : ℕ → Ω → D) (A : Set D) (V : D → X) (ω : Ω) : X :=
  V (Y (firstSuccessIndex (success Y A) ω) ω)

theorem sample_measurable (Y : ℕ → Ω → D) (A : Set D) (V : D → X)
    (hm : ∀ i, Measurable (Y i)) (ha : MeasurableSet A) (hv : Measurable V) :
    Measurable (sample Y A V) := by
  let N := firstSuccessIndex (success Y A)
  have hn : Measurable N := firstSuccessIndex_measurable _ fun i => hm i ha
  intro s hs
  have he : sample Y A V ⁻¹' s =
      ⋃ n, (N ⁻¹' {n}) ∩ (Y n ⁻¹' (V ⁻¹' s)) := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨N ω, rfl, h⟩
    · intro h
      obtain ⟨n,hn',hv'⟩ := Set.mem_iUnion.mp h
      change N ω = n at hn'
      subst n
      exact hv'
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (hn (measurableSet_singleton n)).inter (hm n (hv hs))

omit [IsProbabilityMeasure P] in
theorem independent (Y : ℕ → Ω → D) (A : Set D)
    (hi : iIndepFun Y P) (ha : MeasurableSet A) :
    iIndepSet (success Y A) P := by
  have hind := hi.iIndep
  rw [iIndep_iff] at hind
  rw [iIndepSet_iff]
  intro S F hF
  apply hind
  intro n hn
  have hle : MeasurableSpace.generateFrom {success Y A n} ≤
      MeasurableSpace.comap (Y n) (inferInstance : MeasurableSpace D) := by
    apply MeasurableSpace.generateFrom_le
    intro U hU
    rw [Set.mem_singleton_iff.mp hU]
    exact ⟨A, ha, rfl⟩
  exact hle _ (hF n hn)

/-- Probability of first acceptance at a given index with the returned value in s. -/
theorem marked (Y : ℕ → Ω → D) (A : Set D) (V : D → X)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (ha : MeasurableSet A)
    (hv : Measurable V) (p : ℝ≥0∞) (hp : ∀ n, P (success Y A n) = p)
    (s : Set X) (hs : MeasurableSet s) (q : ℝ≥0∞)
    (hq : ∀ n, P (Y n ⁻¹' (A ∩ V ⁻¹' s)) = p * q) (n : ℕ) :
    P (firstSuccessEvent (success Y A) n ∩ (Y n ⁻¹' (V ⁻¹' s))) =
      P (firstSuccessEvent (success Y A) n) * q := by
  let f : ℕ → Set Ω := fun k =>
    if k = n then Y k ⁻¹' (A ∩ V ⁻¹' s) else (success Y A k)ᶜ
  have he : firstSuccessEvent (success Y A) n ∩ (Y n ⁻¹' (V ⁻¹' s)) =
      ⋂ k ∈ Finset.range (n+1), f k := by
    ext ω
    simp only [firstSuccessEvent, disjointed_eq_inter_compl, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩ k hk
      unfold f
      by_cases hkn : k = n
      · subst k
        rw [ite_eq_left rfl]
        exact ⟨h₁,h₃⟩
      · rw [ite_eq_right hkn]
        exact h₂ k (by omega)
    · intro hall
      have hh := hall n (by omega)
      simp only [f, ite_eq_left rfl] at hh
      refine ⟨⟨hh.1, ?_⟩,hh.2⟩
      intro k hk
      have hk' := hall k (by omega)
      simpa only [f, ite_eq_right (show k ≠ n by omega), Set.mem_compl_iff] using hk'
  have hgen : ∀ k ∈ Finset.range (n+1),
      MeasurableSet[MeasurableSpace.comap (Y k) (inferInstance : MeasurableSpace D)] (f k) := by
    intro k _
    unfold f
    split_ifs
    · exact ⟨A ∩ V ⁻¹' s, ha.inter (hv hs),rfl⟩
    · exact ⟨Aᶜ,ha.compl,rfl⟩
  have hind := hi.iIndep
  rw [iIndep_iff] at hind
  have hf : P (⋂ k ∈ Finset.range (n+1), f k) =
      ∏ k ∈ Finset.range (n+1), P (f k) := hind _ hgen
  have hprod : (∏ k ∈ Finset.range n, P (f k)) = (1-p)^n := by
    calc
      _ = ∏ _k ∈ Finset.range n, (1-p) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkn : k ≠ n := (Finset.mem_range.mp hk).ne
        have hmk : MeasurableSet (success Y A k) := hm k ha
        unfold f
        rw [ite_eq_right hkn, prob_compl_eq_one_sub hmk, hp k]
      _ = _ := by simp
  rw [he, hf, Finset.prod_range_succ, hprod, firstSuccessEvent_probability P (success Y A)
    (fun i => hm i ha) (independent Y A hi ha) _ hp n, mul_assoc]
  simp only [f, ite_eq_left rfl, hq n]

/-- The sampler terminates almost surely, returns the target probability law
and uses exactly M proposals in expectation when one step succeeds with
probability p = 1/M and has accepted submeasure p • q. -/
theorem law (Y : ℕ → Ω → D) (A : Set D) (V : D → X)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (ha : MeasurableSet A)
    (hv : Measurable V) (q : Measure X) [IsProbabilityMeasure q]
    (M : ℝ) (hM : 1 ≤ M)
    (htrial : ∀ n s, MeasurableSet s →
      P (Y n ⁻¹' (A ∩ V ⁻¹' s)) = ENNReal.ofReal (M⁻¹) * q s) :
    P (⋃ n, success Y A n) = 1 ∧ P.map (sample Y A V) = q ∧
      (∫ ω, (firstSuccessIndex (success Y A) ω : ℝ) + 1 ∂P) = M := by
  let B := success Y A
  have hb : ∀ n, MeasurableSet (B n) := fun n => hm n ha
  have hbi : iIndepSet B P := independent Y A hi ha
  have hp (n : ℕ) : P (B n) = ENNReal.ofReal (M⁻¹) := by
    simpa [B, success] using htrial n Set.univ MeasurableSet.univ
  have hterm := eventual_success_probability_one P B hb hbi M hM hp
  refine ⟨hterm, ?_, firstSuccessIndex_expected_proposals P B hb hbi M hM hp⟩
  ext s hs
  rw [Measure.map_apply (sample_measurable Y A V hm ha hv) hs]
  let E := sample Y A V ⁻¹' s
  let C := ⋃ n, B n
  let F := firstSuccessEvent B
  let G := fun n => F n ∩ (Y n ⁻¹' (V ⁻¹' s))
  have hz : P Cᶜ = 0 := by
    rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hb), hterm, tsub_self]
  have he : P E = P (E ∩ C) := by
    apply le_antisymm _ (measure_mono Set.inter_subset_left)
    have hsub : E ⊆ (E ∩ C) ∪ Cᶜ := by
      intro ω h
      by_cases hc : ω ∈ C
      · exact Or.inl ⟨h,hc⟩
      · exact Or.inr hc
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hz,add_zero]))
  have hfirst : (⋃ n, F n) = C := iUnion_disjointed
  have heq : E ∩ C = ⋃ n, G n := by
    rw [← hfirst, Set.inter_iUnion]
    apply congrArg Set.iUnion
    funext n
    ext ω
    have he' (hf : ω ∈ F n) : firstSuccessIndex B ω = n := by
      change ω ∈ firstSuccessIndex B ⁻¹' {n}
      rw [firstSuccessIndex_preimage]
      exact Or.inl hf
    change (V (Y (firstSuccessIndex B ω) ω) ∈ s ∧ ω ∈ F n) ↔
      (ω ∈ F n ∧ V (Y n ω) ∈ s)
    by_cases hf : ω ∈ F n
    · simp only [he' hf, hf, true_and, and_true]
    · simp [hf]
  have hd : Pairwise (fun i j => Disjoint (F i) (F j)) := disjoint_disjointed B
  have hg : Pairwise (fun i j => Disjoint (G i) (G j)) :=
    fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  have hf : ∀ n, MeasurableSet (F n) := firstSuccessEvent_measurable B hb
  have hgm : ∀ n, MeasurableSet (G n) := fun n => (hf n).inter (hm n (hv hs))
  have hsum : (∑' n, P (F n)) = 1 := by
    rw [← measure_iUnion hd hf, hfirst]
    exact hterm
  change P E = _
  rw [he, heq, measure_iUnion hg hgm]
  calc
    _ = ∑' n, P (F n) * q s := tsum_congr fun n =>
      marked Y A V hi hm ha hv _ hp s hs (q s) (fun k => htrial k s hs) n
    _ = _ := by rw [ENNReal.tsum_mul_right, hsum, one_mul]

theorem density {μ : Measure X} (q b : Density μ) (M : ℝ) (hM : 1 ≤ M)
    (hb : ∀ x, 0 < b x)
    (Y : ℕ → Ω → D) (A : Set D) (V : D → X)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (ha : MeasurableSet A)
    (hv : Measurable V)
    (htrial : ∀ n s, MeasurableSet s →
      P (Y n ⁻¹' (A ∩ V ⁻¹' s)) = Rejection.acceptedMeasure q b M s) :
    P (⋃ n, success Y A n) = 1 ∧ P.map (sample Y A V) = q.toMeasure ∧
      (∫ ω, (firstSuccessIndex (success Y A) ω : ℝ) + 1 ∂P) = M := by
  apply law Y A V hi hm ha hv q.toMeasure M hM
  intro n s hs
  rw [htrial n s hs, Rejection.acceptedMeasure_eq q b (zero_lt_one.trans_le hM) hb,
    Measure.smul_apply, smul_eq_mul]

theorem coordinate (n : ℕ) (Y : ℕ → Ω → D) (A : Set D) (V : D → ℝ)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (ha : MeasurableSet A)
    (hv : Measurable V)
    (htrial : ∀ k s, MeasurableSet s → P (Y k ⁻¹' (A ∩ V ⁻¹' s)) =
      Rejection.acceptedMeasure (Proposal.coordinate n) (Proposal.wide n) (3*(n+1:ℝ)) s) :
    P (⋃ k, success Y A k) = 1 ∧ P.map (sample Y A V) = (Proposal.coordinate n).toMeasure ∧
      (∫ ω, (firstSuccessIndex (success Y A) ω : ℝ) + 1 ∂P) = 3*(n+1:ℝ) := by
  have hM : 1 ≤ 3*(n+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact density (Proposal.coordinate n) (Proposal.wide n) _ hM (fun x => gaussianPDFReal_pos 0 (2 * (n : ℝ≥0) + 1) x (by positivity))
    Y A V hi hm ha hv htrial

set_option maxHeartbeats 1000000 in
theorem learned {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty J] [DecidableEq J]
    [DecidableEq ι] (d : ℕ) (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ} (data : Fin s → ι → ℝ) (T : ℕ)
    (Y : ℕ → Ω → D) (A : Set D) (V : D → ι → ℝ)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (ha : MeasurableSet A)
    (hv : Measurable V)
    (htrial : ∀ i S, MeasurableSet S → P (Y i ⁻¹' (A ∩ V ⁻¹' S)) =
      Rejection.acceptedMeasure (GaussianLearner.learnedDensity B m d ε hε hε1 data T)
        (AffineHermite.references J d B m).envelopeDensity
        (ModelRejection.multiplier (J := J) (N := TensorHermite.Index ι d)) S) :
    P (⋃ k, success Y A k) = 1 ∧
    P.map (sample Y A V) = (GaussianLearner.learnedDensity B m d ε hε hε1 data T).toMeasure ∧
    (∫ ω, (firstSuccessIndex (success Y A) ω : ℝ) + 1 ∂P) =
      (Fintype.card J : ℝ) * (Fintype.card (TensorHermite.Index ι d) : ℝ) := by
  let R := AffineHermite.references J d B m
  have hb : ∀ x, 0 < R.envelopeDensity x :=
    R.envelopeDensity_pos fun j x => AffineHermite.gaussianDensity_pos (B j) (m j) x
  exact density (GaussianLearner.learnedDensity B m d ε hε hε1 data T) R.envelopeDensity
    _ (ModelRejection.multiplier_ge_one (J := J) (N := TensorHermite.Index ι d)) hb
    Y A V hi hm ha hv htrial

end GMM.FirstAccepted

end

/-! ## UniformTrial -/
/-!
# A concrete proposal and uniform-coin implementation

Each trial consists of a point from b and an independent uniform coin.
Integrating a vertical section of the acceptance set gives its precise
submeasure, which determines the value law at the first successful trial.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace GMM.UniformTrial
open FirstAccepted RejectionProcess

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X}

abbrev coin : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)

theorem coin_probability : coin Set.univ = 1 := by
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

theorem acceptance_ae (q b : Density μ) (M : ℝ) :
    AEMeasurable (Rejection.acceptance q b M) b.toMeasure :=
  (q.integrable.aestronglyMeasurable.aemeasurable.div
    (b.integrable.aestronglyMeasurable.aemeasurable.const_mul M)).mono_ac
      b.toMeasure_absolutelyContinuous

/-- A measurable representative is used only on a proposal-null set where
the density representation need not be pointwise Borel. -/
def test (q b : Density μ) (M : ℝ) : Set (X × ℝ) :=
  {z | z.2 ≤ (acceptance_ae q b M).mk (Rejection.acceptance q b M) z.1}

theorem measurable_test (q b : Density μ) (M : ℝ) :
    MeasurableSet (test q b M) :=
  measurableSet_le measurable_snd ((acceptance_ae q b M).measurable_mk.comp measurable_fst)

theorem one_draw (q b : Density μ) (M : ℝ)
    (hbound : ∀ x, 0 ≤ Rejection.acceptance q b M x ∧ Rejection.acceptance q b M x ≤ 1)
    (s : Set X) (hs : MeasurableSet s) :
    (b.toMeasure.prod coin) (test q b M ∩ Prod.fst ⁻¹' s) =
      Rejection.acceptedMeasure q b M s := by
  have he := (measurable_test q b M).inter (measurable_fst hs)
  rw [Measure.prod_apply he, Rejection.acceptedMeasure, withDensity_apply _ hs,
    ← lintegral_indicator hs]
  refine lintegral_congr_ae ?_
  filter_upwards [(acceptance_ae q b M).ae_eq_mk] with x hx
  by_cases h : x ∈ s
  · have hsec : Prod.mk x ⁻¹' (test q b M ∩ Prod.fst ⁻¹' s) =
        Set.Iic (Rejection.acceptance q b M x) := by
      ext u
      simp [test, h, hx]
    have hint : Set.Iic (Rejection.acceptance q b M x) ∩ Set.Icc 0 1 =
        Set.Icc 0 (Rejection.acceptance q b M x) := by
      ext u
      exact ⟨fun hh => ⟨hh.2.1,hh.1⟩, fun hh => ⟨hh.2,hh.1,hh.2.trans (hbound x).2⟩⟩
    rw [hsec, Set.indicator_of_mem h, Measure.restrict_apply measurableSet_Iic,
      hint, Real.volume_Icc, sub_zero]
  · have hsec : Prod.mk x ⁻¹' (test q b M ∩ Prod.fst ⁻¹' s) = ∅ := by
      ext u
      simp [h]
    rw [hsec, measure_empty, Set.indicator_of_notMem h]

def draw (q b : Density μ) (M : ℝ) (Y : ℕ → Ω → X × ℝ) : Ω → X :=
  sample Y (test q b M) Prod.fst

theorem repeated (q b : Density μ) (M : ℝ) (hM : 1 ≤ M) (hb : ∀ x, 0 < b x)
    (hbound : ∀ x, 0 ≤ Rejection.acceptance q b M x ∧ Rejection.acceptance q b M x ≤ 1)
    (Y : ℕ → Ω → X × ℝ) (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, P.map (Y i) = b.toMeasure.prod coin) :
    P (⋃ i, success Y (test q b M) i) = 1 ∧ P.map (draw q b M Y) = q.toMeasure ∧
      (∫ ω, (firstSuccessIndex (success Y (test q b M)) ω : ℝ) + 1 ∂P) = M := by
  refine FirstAccepted.density q b M hM hb Y (test q b M) Prod.fst hi hm
    (measurable_test q b M) measurable_fst ?_
  intro i s hs
  have he := (measurable_test q b M).inter (measurable_fst hs)
  rw [← Measure.map_apply (hm i) he, hlaw i, one_draw q b M hbound s hs]

theorem coordinate (n : ℕ) (Y : ℕ → Ω → ℝ × ℝ)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, P.map (Y i) = (Proposal.wide n).toMeasure.prod coin) :
    let q := Proposal.coordinate n
    let b := Proposal.wide n
    let M := 3 * ((n : ℝ)+1)
    P (⋃ i, success Y (test q b M) i) = 1 ∧ P.map (draw q b M Y) = q.toMeasure ∧
      (∫ ω, (firstSuccessIndex (success Y (test q b M)) ω : ℝ) + 1 ∂P) = M := by
  have hM : 1 ≤ 3*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact repeated (Proposal.coordinate n) (Proposal.wide n) _ hM
    (fun x => gaussianPDFReal_pos 0 (2*(n:ℝ≥0)+1) x (by positivity))
    (Proposal.coordinate_rejection n).1 Y hi hm hlaw

set_option maxHeartbeats 1200000 in
theorem learned {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty J] [DecidableEq J]
    [DecidableEq ι] (d : ℕ) (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ} (data : Fin s → ι → ℝ) (T : ℕ)
    (Y : ℕ → Ω → (ι → ℝ) × ℝ) (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, P.map (Y i) =
      (AffineHermite.references J d B m).envelopeDensity.toMeasure.prod coin) :
    let q := GaussianLearner.learnedDensity B m d ε hε hε1 data T
    let b := (AffineHermite.references J d B m).envelopeDensity
    let M := (Fintype.card J : ℝ) * (Fintype.card (TensorHermite.Index ι d) : ℝ)
    P (⋃ i, success Y (test q b M) i) = 1 ∧ P.map (draw q b M Y) = q.toMeasure ∧
      (∫ ω, (firstSuccessIndex (success Y (test q b M)) ω : ℝ) + 1 ∂P) = M := by
  let R := AffineHermite.references J d B m
  have hb : ∀ x, 0 < R.envelopeDensity x :=
    R.envelopeDensity_pos fun j x => AffineHermite.gaussianDensity_pos (B j) (m j) x
  exact repeated (GaussianLearner.learnedDensity B m d ε hε hε1 data T) R.envelopeDensity
    _ (ModelRejection.multiplier_ge_one (J := J) (N := TensorHermite.Index ι d)) hb
    (Proposal.learned_rejection d B m ε hε hε1 data T).1 Y hi hm hlaw

local instance coin_prob : IsProbabilityMeasure coin := ⟨coin_probability⟩

/-- The canonical probability space of the repeated sampler, with the proposal
and the uniform coordinate explicitly independent on every trial. -/
abbrev trials (b : Density μ) : Measure (ℕ → X × ℝ) :=
  Measure.infinitePi (fun _ : ℕ => b.toMeasure.prod coin)

abbrev trial (i : ℕ) (ω : ℕ → X × ℝ) := ω i

theorem trials_independent (b : Density μ) : iIndepFun trial (trials b) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => b.toMeasure.prod coin)
    (X := fun _ => id) (fun _ => measurable_id)

theorem trial_law (b : Density μ) (i : ℕ) :
    (trials b).map (trial i) = b.toMeasure.prod coin :=
  Measure.infinitePi_map_eval (fun _ : ℕ => b.toMeasure.prod coin) i

/-- The scalar sampler on streams of wide Gaussian proposals and uniform coins. -/
theorem coordinate_sampler (n : ℕ) :
    let q := Proposal.coordinate n
    let b := Proposal.wide n
    let M := 3 * ((n : ℝ)+1)
    trials b (⋃ i, success trial (test q b M) i) = 1 ∧
    (trials b).map (draw q b M trial) = q.toMeasure ∧
      (∫ ω, (firstSuccessIndex (success trial (test q b M)) ω : ℝ) + 1 ∂trials b) = M :=
  coordinate n trial (trials_independent (Proposal.wide n)) (fun i => measurable_pi_apply i)
    (trial_law (Proposal.wide n))

set_option maxHeartbeats 1200000 in
/-- A concrete stream of independent envelope draws and uniform coins suffices
for exact sampling, for every possible data vector and every iteration count. -/
theorem learned_sampler {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty J] [DecidableEq J]
    [DecidableEq ι] (d : ℕ) (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ} (data : Fin s → ι → ℝ) (T : ℕ) :
    let q := GaussianLearner.learnedDensity B m d ε hε hε1 data T
    let b := (AffineHermite.references J d B m).envelopeDensity
    let M := (Fintype.card J : ℝ) * (Fintype.card (TensorHermite.Index ι d) : ℝ)
    trials b (⋃ i, success trial (test q b M) i) = 1 ∧
    (trials b).map (draw q b M trial) = q.toMeasure ∧
      (∫ ω, (firstSuccessIndex (success trial (test q b M)) ω : ℝ) + 1 ∂trials b) = M := by
  let b := (AffineHermite.references J d B m).envelopeDensity
  exact learned d B m ε hε hε1 data T trial (trials_independent b)
    (fun i => measurable_pi_apply i) (trial_law b)

end GMM.UniformTrial

end

/-! ## WellResources -/
/-!
# Explicit resources for the well-conditioned learner

The rounded moment order, rows, anchor count, number of blocks and PSD
budgets are those of the learner. Each block consumes three batches, one
for means and two for pairs. The per-call exponent r is the external
algorithm's arithmetic cost parameter.
-/
noncomputable section
open scoped BigOperators

namespace GMM.WarmStart

theorem repeats_eq (w δ : ℝ) : repeats w δ = General.blocks w δ := by
  unfold repeats General.blocks
  rw [show (1/w)/(δ/2) = 1/(w*(δ/2)) by simp only [div_eq_mul_inv, mul_inv_rev]; ring]

theorem momentOrder_le {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    (momentOrder w : ℝ) ≤ 6 * Real.log (2/w) := by
  have he : Real.log (4/w^2) = 2 * Real.log (2/w) := by
    rw [show (4:ℝ)/w^2 = (2/w)^2 by rw [div_pow]; norm_num, Real.log_pow]
    norm_num
  have h2 : (1:ℝ)/2 ≤ Real.log (2/w) := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
      ((le_div_iff₀ hw).mpr (by linarith)))
    have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at ht
    linarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ Real.log (4/w^2) by linarith)
  unfold momentOrder
  rw [Nat.cast_add, Nat.cast_one]
  linarith

namespace Plan

variable {ι : Type*} [Fintype ι] {n m h : ℕ} (p : Plan ι n m h)

private theorem const_pow {q : ℝ} (hq : 2 ≤ q) (k : ℕ) :
    (2:ℝ)^k ≤ q^k := pow_le_pow_left₀ (by norm_num) hq _

theorem weight_le {q : ℝ} (hq : 2 ≤ q) : p.w⁻¹ ≤ q^(2*h) := by
  have hw := p.hw
  have hq0 : 0 < q := by linarith
  have hlog : (1:ℝ)/2 ≤ Real.log q := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2) hq)
    have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at ht
    linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  have hle : p.w⁻¹ ≤ 4/p.w^2 := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) p.small).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  exact ((Real.log_le_log (by positivity) hle).trans p.order_log).trans
    (by nlinarith [Nat.cast_nonneg (α := ℝ) h])

theorem draw_bound {q : ℝ} (hq : 2 ≤ q) (hm : m = draws p.w) :
    (m:ℝ)+1 ≤ q^(9+2*h) := by
  have hw := p.hw
  have hq1 : 1 ≤ q := by linarith
  have ha := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log 100 / p.w from
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hw.le)
  have hl : Real.log 100 ≤ 100 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  rw [hm, draws, pow_add]
  rw [div_eq_mul_inv] at ha ⊢
  have hb := const_pow hq 9
  norm_num at hb
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ q^(2*h) from
    pow_nonneg (by linarith) _)
  linarith [p.weight_le hq, show 1 ≤ q^(2*h) from one_le_pow₀ hq1,
    mul_le_mul_of_nonneg_right hl (inv_pos.mpr hw).le]

theorem row_bound (hd : 1 ≤ (Fintype.card ι : ℝ))
    (hn : n = rows (Fintype.card ι) h p.w) :
    (n:ℝ) ≤ ((Fintype.card ι:ℝ)+1)^(12+28*h) := by
  let d : ℝ := Fintype.card ι
  let q := d+1
  have hw := p.hw
  have hq : 2 ≤ q := by unfold q d; linarith
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hw2 : (p.w⁻¹)^2 ≤ q^(4*h) := by
    rw [show 4*h = 2*h*2 by omega, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (p.weight_le hq) _
  have hw4 : ((p.w⁻¹)^2)^2 ≤ q^(28*h) := by
    refine (pow_le_pow_left₀ (by positivity) hw2 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hq1 (by omega)
  have hbase : 32*d ≤ q^6 := by
    have hc := const_pow hq 5
    norm_num at hc
    rw [pow_succ q 5]
    exact mul_le_mul hc (by unfold q; linarith) (by unfold d; positivity) (by positivity)
  have hprod : (32*d)^(4*h) * (p.w⁻¹)^2 ≤ q^(28*h) := by
    have hd0 : 0 ≤ d := by unfold d; positivity
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase (4*h)) hw2
      (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_mul, ← pow_add, show 6*(4*h)+4*h = 28*h by omega]
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 800)
  have ht := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log 800 / (p.w^2)^2 +
      800 * (32*d)^(4*h)/p.w^2 by positivity)
  simp only [div_eq_mul_inv, ← inv_pow, mul_assoc] at ht
  have hu : Real.log 800 ≤ 800 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 800)]
  have hc := const_pow hq 12
  norm_num at hc
  have hh : 1 ≤ q^(28*h) := one_le_pow₀ hq1
  rw [hn]
  change ((Nat.ceil (2 * Real.log 800 / (p.w^2)^2 + 800 * (32*d)^(4*h)/p.w^2) + 1 : ℕ) : ℝ)
      ≤ q^(12+28*h)
  rw [Nat.cast_add, Nat.cast_one, pow_add]
  simp only [div_eq_mul_inv, ← inv_pow, mul_assoc]
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg ((p.w⁻¹)^2)),
    mul_le_mul_of_nonneg_right hc (pow_nonneg hq0 (28*h))]

theorem slots_bound {q : ℝ} (hq : 2 ≤ q) (hm : m = draws p.w) :
    (Fintype.card (Slots p.config):ℝ) ≤ q^(18+8*h) := by
  have hw := p.hw
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hm0 : (m:ℝ) ≤ q^(9+2*h) := by linarith [p.draw_bound hq hm]
  have hm1 : (m:ℝ)*p.w⁻¹ ≤ q^(9+4*h) := by
    refine (mul_le_mul hm0 (p.weight_le hq) (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_add, show 9+2*h+2*h = 9+4*h by omega]
  have hw2 : (p.w⁻¹)^2 ≤ q^(4*h) := by
    rw [show 4*h = 2*h*2 by omega, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (p.weight_le hq) _
  have hmean : (meanSize p.config : ℝ) ≤ q^(5+(9+4*h)) := by
    change ((Nat.ceil ((m:ℝ) * (4/(p.w/4)))+1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one, pow_add,
      show (4:ℝ)/(p.w/4) = 16 * p.w⁻¹ by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring]
    have ht := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*(16*p.w⁻¹) by positivity)
    have hc := const_pow hq 5
    norm_num at hc
    have h1 : 1 ≤ q^(9+4*h) := one_le_pow₀ hq1
    linarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hq0 (9+4*h))]
  have hcov : (covSize p.config : ℝ) ≤ q^(4+4*h) := by
    change ((Nat.ceil ((4:ℝ)/(p.w^2/2))+1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one, pow_add,
      show (4:ℝ)/(p.w^2/2) = 8*(p.w⁻¹)^2 by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow]
        ring]
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 8*(p.w⁻¹)^2 by positivity)
    have hc := const_pow hq 4
    norm_num at hc
    have h1 : 1 ≤ q^(4*h) := one_le_pow₀ hq1
    linarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hq0 (4*h))]
  unfold Slots
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  refine (mul_le_mul hmean hcov (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, show 5+(9+4*h)+(4+4*h) = 18+8*h by omega]

/-- A common exponent for one warm block. The third term absorbs the
external per-call cost after substituting the chosen batch size. -/
def workExponent (r h : ℕ) := 20 + 30*h + (16+28*h)*(r*h+1)

def wellExponent (r h : ℕ) (κ K ε : ℝ) : ℕ :=
  max 6 (max (2*workExponent r h + 1)
    (Nat.ceil (87 * (κ^3 * (errorFactor 4 K * h)^2) + 12*κ*Real.log ε⁻¹)))

theorem block_cost (hd : 1 ≤ (Fintype.card ι : ℝ))
    (hn : n = rows (Fintype.card ι) h p.w) (hm : m = draws p.w) (r : ℕ) :
    let q := (Fintype.card ι:ℝ)+1
    ((m:ℝ)+1) * ((n:ℝ)*q^2)^(r*h+1) ≤ q^(workExponent r h) := by
  intro q
  have hq : 2 ≤ q := by unfold q; linarith
  have hq0 : 0 ≤ q := by linarith
  have hbase : (n:ℝ) * q^2 ≤ q^(16+28*h) := by
    refine (mul_le_mul_of_nonneg_right (p.row_bound hd hn) (sq_nonneg q)).trans ?_
    change q^(12+28*h) * q^2 ≤ _
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  refine (mul_le_mul (p.draw_bound hq hm)
    (pow_le_pow_left₀ (by positivity) hbase (r*h+1)) (by positivity) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by unfold workExponent; omega)

theorem slots_size :
    Fintype.card (Slots p.config) =
      (Nat.ceil ((m:ℝ)*(4/(p.w/4))) + 1) * (Nat.ceil (4/(p.w^2/2)) + 1) := by
  unfold Slots
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rfl

variable [Nonempty ι] [DecidableEq ι]

/-- Theorem 1.5 with the numerical choices of Appendix D. T bounds one
block including all m mean calls, the covariance call and the surrounding
arithmetic. L controls the PSD projections. The first two conclusions count
the concatenated list slots and the actual warm samples. -/
theorem total_resources
    (hh : h = momentOrder p.w) (hn : n = rows (Fintype.card ι) h p.w)
    (hm : m = draws p.w) (hc : p.C = 4)
    (r : ℕ) (ε δ T L : ℝ)
    (he : 0 < ε) (he1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : T ≤ ((m:ℝ)+1) * ((n:ℝ)*((Fintype.card ι:ℝ)+1)^2)^(r*h+1))
    (hL0 : 0 ≤ L) (hL : L ≤ ((Fintype.card ι:ℝ)+1)^workExponent r h) :
    let E := wellExponent r h (p.β/p.α) p.K ε
    let D := WellConditioned.degree ε (p.β/p.α) p.config.H
    let d : ℝ := Fintype.card ι
    let b : ℝ := repeats p.w δ
    let J := Fin (repeats p.w δ) × Slots p.config
    let s : ℝ := GaussianLearner.sampleCount (J := J) (ι := ι) D ε (δ/2)
    let R : ℝ := GaussianLearner.iterationCount (J := J) (ι := ι) D ε
    let N : ℝ := Fintype.card (TensorHermite.Index ι D)
    (h:ℝ) ≤ 6 * Real.log (2/p.w) ∧
    (Fintype.card J:ℝ) ≤ Complexity.cap d E (δ/2) ∧
    b * (3*n) ≤ Complexity.cap d E (δ/2) ∧
    b * (3*n) + s ≤ (d+1)^(E*33) * (1 + Real.log (2/(δ/2)))^33 ∧
    b * T + Complexity.work (Fintype.card J) d N s R L ≤
      (d+1)^(E*57) * (1 + Real.log (2/(δ/2)))^57 := by
  intro E D d b J s R N
  let q := d+1
  let K := workExponent r h
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
  have hq : 2 ≤ q := by unfold q; linarith
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hE : 6 ≤ E := le_max_left _ _
  have hK : 2*K+1 ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hw : p.w⁻¹ ≤ q^K := (p.weight_le hq).trans
    (pow_le_pow_right₀ hq1 (by unfold K workExponent; omega))
  have hb : b = General.blocks p.w δ := congrArg Nat.cast (repeats_eq p.w δ)
  have lift (x : ℝ) (hx : x ≤ q^K) : b*x ≤ Complexity.cap d E (δ/2) := by
    rw [hb]
    exact General.amplified_le p.hw p.hw1 hδ hδ1 hd hK hw hx
  have hj : (Fintype.card J:ℝ) ≤ Complexity.cap d E (δ/2) := by
    unfold J
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact lift _ ((p.slots_bound hq hm).trans
      (pow_le_pow_right₀ hq1 (by unfold K workExponent; omega)))
  have hnw : b*(3*n) ≤ Complexity.cap d E (δ/2) := by
    apply lift
    have h3 : 3 ≤ q^2 := by nlinarith
    refine (mul_le_mul h3 (p.row_bound hd hn) (by positivity) (by positivity)).trans ?_
    change q^2 * q^(12+28*h) ≤ _
    rw [← pow_add]
    exact pow_le_pow_right₀ hq1 (by unfold K workExponent; omega)
  have htw := lift T (hT.trans (p.block_cost hd hn hm r))
  have hl : L ≤ Complexity.cap d E (δ/2) := by
    have hb1 : 1 ≤ b := by
      unfold b
      exact_mod_cast (show 1 ≤ repeats p.w δ by unfold repeats; omega)
    exact (le_mul_of_one_le_left hL0 hb1).trans (lift L hL)
  have hκ : 1 ≤ p.β/p.α := (le_div_iff₀ p.hα).mpr (by simpa using p.hβ)
  have hbound : 87 * ((p.β/p.α)^3 * p.config.H^2) +
      12*(p.β/p.α)*Real.log ε⁻¹ ≤ (E:ℝ) := by
    have heq : p.config.H = errorFactor 4 p.K * h := by
      change errorFactor p.C p.K * h = _
      rw [hc]
    rw [heq]
    exact (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  have hD : D ≤ E := by
    have ht := WellConditioned.degree_le he he1 hκ p.config.hH
    rw [one_div] at ht
    exact Nat.cast_le.mp (ht.trans hbound)
  have hlog : 0 ≤ Real.log ε⁻¹ := by
    apply Real.log_nonneg
    rw [← one_div, le_div_iff₀ he, one_mul]
    exact he1
  have heE : 2 * Real.log ε⁻¹ ≤ (E:ℝ) := by
    have hpos : 0 ≤ (p.β/p.α)^3 * p.config.H^2 :=
      mul_nonneg (pow_nonneg (zero_le_one.trans hκ) _) (sq_nonneg _)
    linarith only [hpos, hbound, hlog, mul_le_mul_of_nonneg_right hκ hlog]
  refine ⟨(Nat.cast_le.mpr hh.le).trans (momentOrder_le p.hw p.hw1), hj, hnw, ?_⟩
  exact Complexity.total_resources (J := Fin (repeats p.w δ) × Slots p.config)
    (ι := ι) hd hE hD he he1 heE (by positivity : 0 < δ/2) (by linarith)
    hj hL0 hl hnw htw

end Plan
end GMM.WarmStart

end

/-! ## WellRate -/
/-!
# Dependence of the well-conditioned resource exponent on the weight

After substituting the prescribed order, the exponent is a sum of a
condition-number cubed times a squared logarithm of the reciprocal weight
and a condition-number times a logarithm of the reciprocal accuracy.
-/
noncomputable section

namespace GMM.WarmStart.Plan

theorem decoder_exponent_le (r h : ℕ) (hh : 0 < h) :
    2*workExponent r h + 1 ≤ 189 * (r+1) * h^2 := by
  have ht : h ≤ h^2 := by nlinarith
  have hu := Nat.mul_le_mul_left r ht
  unfold workExponent
  nlinarith [Nat.zero_le (r*h^2)]

variable {ι : Type*} [Fintype ι] {n m h : ℕ} (p : Plan ι n m h)

/-- Explicit upper bound on the exponent common to both resource bounds in
`Plan.total_resources`. Its only auxiliary parameters are the decoder's cost
constant r and accuracy constant K. -/
theorem wellExponent_le (r : ℕ) (hh : h = momentOrder p.w)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    (wellExponent r h (p.β/p.α) p.K ε : ℝ) ≤
      (190*((r:ℝ)+1) + 87*(errorFactor 4 p.K)^2) * (p.β/p.α)^3 *
        (6 * Real.log (2/p.w))^2 + 12*(p.β/p.α)*Real.log ε⁻¹ := by
  let κ := p.β/p.α
  let A := errorFactor 4 p.K
  have hκ : 1 ≤ κ := (le_div_iff₀ p.hα).mpr (by simpa using p.hβ)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hκ3 : 1 ≤ κ^3 := one_le_pow₀ hκ
  have hl : 0 ≤ Real.log ε⁻¹ := by
    apply Real.log_nonneg
    rw [← one_div, le_div_iff₀ he, one_mul]
    exact he1
  have hr : 1 ≤ (r:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast p.hpos
  have hm : 1 ≤ ((r:ℝ)+1)*(h:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hh1)
  have hd : 0 ≤ 87 * (κ^3 * (A*h)^2) := by positivity
  have hlog : 0 ≤ 12*κ*Real.log ε⁻¹ := by positivity
  have hc := Nat.ceil_lt_add_one (add_nonneg hd hlog)
  have hw : ((2 * workExponent r h + 1 : ℕ):ℝ) ≤ 189*((r:ℝ)+1)*(h:ℝ)^2 := by
    exact_mod_cast decoder_exponent_le r h p.hpos
  have hhr : (h:ℝ) ≤ 6 * Real.log (2/p.w) :=
    (Nat.cast_le.mpr hh.le).trans (momentOrder_le p.hw p.hw1)
  calc
    _ ≤ 190*((r:ℝ)+1)*(h:ℝ)^2 + 87*(κ^3*(A*h)^2) + 12*κ*Real.log ε⁻¹ := by
      change ((max 6 (max (2 * workExponent r h + 1)
        (Nat.ceil (87*(κ^3*(A*h)^2) + 12*κ*Real.log ε⁻¹))) : ℕ):ℝ) ≤ _
      rw [Nat.cast_max, Nat.cast_max, Nat.cast_ofNat]
      refine max_le ?_ (max_le ?_ ?_) <;> linarith only [hm, hd, hlog, hc, hw]
    _ ≤ 190*(κ^3*(((r:ℝ)+1)*(h:ℝ)^2)) + 87*(κ^3*(A*h)^2) + 12*κ*Real.log ε⁻¹ := by
      have ht := le_mul_of_one_le_left (zero_le_one.trans hm) hκ3
      linarith only [ht]
    _ = (190*((r:ℝ)+1) + 87*A^2) * κ^3 * (h:ℝ)^2 + 12*κ*Real.log ε⁻¹ := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhr 2) (by positivity)) le_rfl

end GMM.WarmStart.Plan

end

/-! ## GeneralRate -/
/-!
# Explicit choice of the block size in Section C

For a decoder with sample threshold at most (d+1)^K, at most 2^K slots
and per-call work at most m^K, a block of (d+1)^(2K+9) observations
also suffices for the inlier-count estimate. The resulting common exponent
is quadratic in K. As in the fitting analysis the operation count includes
a separate projection multiplier.
-/

noncomputable section
namespace GMM.General

def decoderRows (d K : ℕ) : ℕ := (d+1)^(K*2+9)

def decoderExponent (K : ℕ) : ℕ := (K*2+9)*(K+1)

/-- The dimension exponent grows quadratically in the common decoder
parameter and linearly in the logarithm of reciprocal accuracy. -/
theorem exponent_le (K : ℕ) {ε Δ : ℝ} (hΔ : 1 ≤ Δ) (he : 0 < ε) (he1 : ε ≤ 1) :
    (exponent (decoderExponent K) ε Δ : ℝ) ≤
    6 + 2 * (((K:ℝ)*2+9)*((K:ℝ)+1)) + 5000*Δ^3 + 12*Δ*Real.log ε⁻¹ := by
  have hl : 0 ≤ Real.log ε⁻¹ := by
    apply Real.log_nonneg
    rw [← one_div, le_div_iff₀ he, one_mul]
    exact he1
  have hΔ0 := zero_lt_one.trans_le hΔ
  have ha : 0 ≤ 5000*Δ^3 := by positivity
  have hb : 0 ≤ 12*Δ*Real.log ε⁻¹ := by positivity
  have hd : 0 ≤ ((K:ℝ)*2+9)*((K:ℝ)+1) := by positivity
  have hc := Nat.ceil_lt_add_one (add_nonneg ha hb)
  unfold exponent decoderExponent
  rw [Nat.cast_max, Nat.cast_max]
  push_cast
  refine max_le ?_ (max_le ?_ ?_) <;> linarith only [ha, hb, hd, hc]

theorem decoderRows_cast (d K : ℕ) :
    (decoderRows d K : ℝ) = ((d:ℝ)+1)^(K*2+9) := by
  simp only [decoderRows, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- The first two conclusions discharge the sample-size requirements of the
external routine. The last conclusion discharges the counting premise of
the ordinary IID fitting theorem. -/
theorem decoderRows_spec {d K : ℕ} {wmin : ℝ} (hd : 1 ≤ (d:ℝ)) (hmin : 0 < wmin)
    (hw : wmin⁻¹ ≤ ((d:ℝ)+1)^K) :
    0 < decoderRows d K ∧ (d+1)^K ≤ decoderRows d K ∧
    2 * Real.log 200 / wmin^2 ≤ (decoderRows d K : ℝ) := by
  refine ⟨by unfold decoderRows; positivity, ?_, ?_⟩
  · exact pow_le_pow_right₀ (by omega : 1 ≤ d+1) (by omega : K ≤ K*2+9)
  have hlog : 2 * Real.log 200 ≤ ((d:ℝ)+1)^9 := by
    calc
      _ ≤ (2:ℝ)^9 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200)]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 9
  rw [decoderRows_cast, pow_add, pow_mul, div_eq_mul_inv, ← inv_pow, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hw 2) hlog
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (by positivity)

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J]

/-- Substitution of the per-call bounds of Proposition C.2 into the full
sample and arithmetic counts, at the concrete block size above. -/
theorem total_from_decoder (K : ℕ) (wmin Δ ε δ T L : ℝ)
    (hmin : 0 < wmin) (hmin1 : wmin ≤ 1) (hΔ : 1 ≤ Δ)
    (he : 0 < ε) (he1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 1 ≤ (Fintype.card ι : ℝ))
    (hweight : wmin⁻¹ ≤ ((Fintype.card ι : ℝ)+1)^K)
    (hj : (Fintype.card J : ℝ) ≤ 2^K)
    (hT : T ≤ (decoderRows (Fintype.card ι) K : ℝ)^K)
    (hL0 : 0 ≤ L) (hL : L ≤ ((Fintype.card ι : ℝ)+1)^decoderExponent K) :
    let E := exponent (decoderExponent K) ε Δ
    let D := GaussianLearner.degree ε Δ
    let d : ℝ := Fintype.card ι
    let m := decoderRows (Fintype.card ι) K
    let b : ℝ := blocks wmin δ
    let n : ℝ := GaussianLearner.sampleCount (J := Fin (blocks wmin δ) × J)
      (ι := ι) D ε (δ/2)
    let R : ℝ := GaussianLearner.iterationCount (J := Fin (blocks wmin δ) × J)
      (ι := ι) D ε
    let N : ℝ := Fintype.card (TensorHermite.Index ι D)
    b * m + n ≤ (d+1)^(E*33) * (1 + Real.log (2/(δ/2)))^33 ∧
    b * T + Complexity.work (b * Fintype.card J) d N n R L ≤
      (d+1)^(E*57) * (1 + Real.log (2/(δ/2)))^57 := by
  have hq : 1 ≤ (Fintype.card ι : ℝ)+1 := by linarith
  have hm : K*2+9 ≤ decoderExponent K := by
    rw [decoderExponent, Nat.mul_add, Nat.mul_one]
    omega
  have hk : ((Fintype.card ι : ℝ)+1)^K ≤ ((Fintype.card ι : ℝ)+1)^decoderExponent K :=
    pow_le_pow_right₀ hq (by omega)
  refine total_resources (ι := ι) (J := J) (decoderRows (Fintype.card ι) K)
    (decoderExponent K) wmin Δ ε δ T L hmin hmin1 hΔ he he1 hδ hδ1 hd
    (hweight.trans hk) ?_ ?_ ?_ hL0 hL
  · rw [decoderRows_cast]
    exact pow_le_pow_right₀ hq hm
  · have h2 : 2 ≤ (Fintype.card ι : ℝ)+1 := by linarith
    exact hj.trans ((pow_le_pow_left₀ (by norm_num) h2 K).trans hk)
  · refine hT.trans ?_
    rw [decoderRows_cast, ← pow_mul]
    apply pow_le_pow_right₀ hq
    rw [decoderExponent, Nat.mul_add, Nat.mul_one]
    omega

end GMM.General

end

/-! ## WarmRate -/
/-!
# Warm-stage resource bounds for Lemma D.1

The list bound is independent of the ambient dimension. The number of rows
and the work use different exponents. None of these three bounds depends
on the final density accuracy.
-/
noncomputable section

namespace GMM.WarmStart

theorem weight_log_lower {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    (1:ℝ)/2 ≤ Real.log (2/w) := by
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
    ((le_div_iff₀ hw).mpr (by linarith)))
  have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at ht
  linarith

theorem repeats_le_logs {w δ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (repeats w δ : ℝ) ≤ 16 * Real.log (2/w) * Real.log (2/δ) := by
  have hx := weight_log_lower hw hw1
  have hy := weight_log_lower hδ hδ1
  have hf : (1:ℝ)/2 ≤ Real.log 50 := by
    have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 50)
    norm_num at ht
    linarith
  have hf0 : 0 < Real.log 50 := by linarith
  have hi : 1 ≤ 1/w := (le_div_iff₀ hw).mpr (by simpa using hw1)
  have harg : 1 ≤ (1/w)/(δ/2) := (le_div_iff₀ (by positivity : 0 < δ/2)).mpr (by linarith)
  have hs : Real.log ((1/w)/(δ/2)) ≤ Real.log (2/w) + Real.log (2/δ) := by
    rw [show (1/w)/(δ/2) = (1/w)*(2/δ) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
    exact add_le_add (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by norm_num) hw.le)) le_rfl
  have hq : Real.log ((1/w)/(δ/2)) / Real.log 50 ≤
      2*(Real.log (2/w) + Real.log (2/δ)) := by
    apply (div_le_iff₀ hf0).mpr
    linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ Real.log (2/w) + Real.log (2/δ)
      by linarith)]
  have hc := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg harg) hf0.le)
  unfold repeats
  rw [Nat.cast_add, Nat.cast_one]
  nlinarith only [hx, hy, hc, hq,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

namespace Plan

variable {ι : Type*} [Fintype ι] {n m h : ℕ} (p : Plan ι n m h)

theorem slots_le_weight (hm : m = draws p.w) :
    (Fintype.card (Slots p.config):ℝ) ≤ 100000 * (p.w⁻¹)^4 := by
  have hw := p.hw
  have hi : 1 ≤ p.w⁻¹ := by
    rw [← one_div, le_div_iff₀ hw, one_mul]
    exact p.hw1
  have hi2 : 1 ≤ (p.w⁻¹)^2 := one_le_pow₀ hi
  have hd : (m:ℝ) ≤ 512 * p.w⁻¹ := by
    have ha := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log 100 / p.w from
      div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hw.le)
    have hl : Real.log 100 ≤ 100 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
    refine (Nat.cast_le.mpr hm.le).trans ?_
    unfold draws
    rw [div_eq_mul_inv] at ha ⊢
    linarith [mul_le_mul_of_nonneg_right hl (inv_pos.mpr hw).le]
  have hm' : (meanSize p.config:ℝ) ≤ 10000 * (p.w⁻¹)^2 := by
    change ((Nat.ceil ((m:ℝ) * (4/(p.w/4)))+1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one, show (4:ℝ)/(p.w/4) = 16 * p.w⁻¹ by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring]
    have ht := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*(16*p.w⁻¹) by positivity)
    have hdm := mul_le_mul_of_nonneg_right hd (inv_pos.mpr hw).le
    rw [mul_assoc, ← sq] at hdm
    linarith only [hi2, ht, hdm]
  have hc' : (covSize p.config:ℝ) ≤ 10 * (p.w⁻¹)^2 := by
    change ((Nat.ceil ((4:ℝ)/(p.w^2/2))+1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one, show (4:ℝ)/(p.w^2/2) = 8*(p.w⁻¹)^2 by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow]
      ring]
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 8*(p.w⁻¹)^2 by positivity)
    linarith only [hi2,ht]
  unfold Slots
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul hm' hc' (by positivity) (by positivity)).trans_eq (by ring)

/-- Counts for the concatenation of all warm blocks in Lemma D.1.
The per-block budget includes the m anchor calls and the matrix call. -/
theorem warm_resources (hd : 1 ≤ (Fintype.card ι:ℝ))
    (hn : n = rows (Fintype.card ι) h p.w) (hm : m = draws p.w)
    (r : ℕ) (δ T : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : T ≤ ((m:ℝ)+1) * ((n:ℝ)*((Fintype.card ι:ℝ)+1)^2)^(r*h+1)) :
    let q := (Fintype.card ι:ℝ)+1
    let b : ℝ := repeats p.w δ
    let J := Fin (repeats p.w δ) × Slots p.config
    (Fintype.card J:ℝ) ≤ 1600000 * (p.w⁻¹)^4 * Real.log (2/p.w) * Real.log (2/δ) ∧
    b * (3*n) ≤ q^(49*h) * Real.log (2/δ) ∧
    b * T ≤ q^(102*(r+1)*h^2) * Real.log (2/δ) := by
  intro q b J
  have hw := p.hw
  have hh := p.hpos
  have hq : 2 ≤ q := by unfold q; linarith
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hb : b ≤ 16*Real.log (2/p.w)*Real.log (2/δ) :=
    repeats_le_logs hw p.hw1 hδ hδ1
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hl : 0 ≤ Real.log (2/δ) := by linarith [weight_log_lower hδ hδ1]
  constructor
  · unfold J
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    refine (mul_le_mul hb (p.slots_le_weight hm) (by positivity) (hb0.trans hb)).trans_eq ?_
    ring
  have hb' : b ≤ q^(7*h)*Real.log (2/δ) := by
    have hu : Real.log (2/p.w) ≤ 2 * p.w⁻¹ := by
      have ht := Real.log_le_sub_one_of_pos (show 0 < 2/p.w by positivity)
      rw [div_eq_mul_inv] at ht ⊢
      linarith
    have h32 : 32 ≤ q^5 := by
      have ht := pow_le_pow_left₀ (by norm_num) hq 5
      norm_num at ht
      exact ht
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hl)
    calc
      _ ≤ 32 * p.w⁻¹ := by linarith
      _ ≤ q^5 * q^(2*h) :=
        mul_le_mul h32 (p.weight_le hq) (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hq1 (by omega)
  have lift {x : ℝ} {k : ℕ} (hx : x ≤ q^k) :
      b*x ≤ q^(7*h+k)*Real.log (2/δ) := by
    refine ((mul_le_mul_of_nonneg_left hx hb0).trans
      (mul_le_mul_of_nonneg_right hb' (pow_nonneg hq0 k))).trans_eq ?_
    rw [pow_add]
    ring
  constructor
  · have h3 : (3:ℝ) ≤ q^2 := by nlinarith
    have hu : 3*(n:ℝ) ≤ q^(42*h) := by
      refine (mul_le_mul h3 (p.row_bound hd hn) (by positivity) (by positivity)).trans ?_
      change q^2*q^(12+28*h) ≤ _
      rw [← pow_add]
      exact pow_le_pow_right₀ hq1 (by omega)
    simpa only [show 7*h+42*h = 49*h by omega] using lift hu
  · refine (lift (hT.trans (p.block_cost hd hn hm r))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 ?_) hl)
    have hh2 : h ≤ h^2 := by nlinarith
    nlinarith only [hh2, decoder_exponent_le r h hh, Nat.zero_le (r*h^2), Nat.zero_le (h^2)]

end Plan
end GMM.WarmStart

end

/-! ## Symmetric -/
/-!
# Stability of the symmetric whitening map

For two raw estimates we use the eigenbasis of the first symmetric part
on the left and that of the second on the right. In these coordinates
each entry of the difference is an eigenvalue difference times an overlap
of two eigenvectors. The scalar Lipschitz bound therefore transfers to the
Frobenius norm. This avoids any measurable choice of eigenvectors.
-/

noncomputable section
open Matrix MeasureTheory
open scoped BigOperators
namespace GMM.Whitening
open WellConditioned Clipping

private theorem clip_sub (a b x y : ℝ) :
    clip a b x - clip a b y ≤ |x-y| := by
  have h : max a x - max a y ≤ |x-y| := by
    rw [sub_le_iff_le_add]
    exact max_le ((le_max_left a y).trans (le_add_of_nonneg_left (abs_nonneg _)))
      ((sub_le_iff_le_add.mp (le_abs_self (x-y))).trans
        (add_le_add (le_refl _) (le_max_right a y)))
  unfold clip
  rcases le_total b (max a y) with hy | hy
  · rw [min_eq_left hy]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans (abs_nonneg _)
  · rw [min_eq_right hy]
    exact (sub_le_sub (min_le_right _ _) (le_refl _)).trans h

private theorem inv_sqrt_clip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x y : ℝ) :
    |(Real.sqrt (clip a b x))⁻¹ - (Real.sqrt (clip a b y))⁻¹| ≤
      ((Real.sqrt a)^3)⁻¹ * |x-y| := by
  let u := Real.sqrt (clip a b x)
  let v := Real.sqrt (clip a b y)
  have h₀ : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hu : Real.sqrt a ≤ u := Real.sqrt_le_sqrt (clip_mem hab x).1
  have hv : Real.sqrt a ≤ v := Real.sqrt_le_sqrt (clip_mem hab y).1
  have h₁ : 0 < u := h₀.trans_le hu
  have h₂ : 0 < v := h₀.trans_le hv
  have he : u*v*(u+v) * (u⁻¹ - v⁻¹) = v^2 - u^2 := by
    field_simp
    ring
  have hk : (Real.sqrt a)^3 ≤ u*v*(u+v) := by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul hu hv h₀.le h₁.le)
      (hu.trans (le_add_of_nonneg_right h₂.le)) h₀.le (mul_pos h₁ h₂).le
  rw [le_inv_mul_iff₀ (pow_pos h₀ 3)]
  calc
    _ ≤ u*v*(u+v) * |u⁻¹ - v⁻¹| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    _ = |v^2-u^2| := by
      rw [← he, abs_mul, abs_of_pos (show 0 < u*v*(u+v) by positivity)]
    _ = |clip a b y - clip a b x| := by
      unfold u v
      rw [Real.sq_sqrt (ha.le.trans (clip_mem hab y).1),
        Real.sq_sqrt (ha.le.trans (clip_mem hab x).1)]
    _ ≤ |x-y| := by
      rw [abs_le]
      have h := clip_sub a b y x
      rw [abs_sub_comm y x] at h
      exact ⟨by linarith only [clip_sub a b x y], h⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rotate_two (U V X : Matrix ι ι ℝ)
    (hu : U * U.transpose = 1) (hv : V * V.transpose = 1) :
    frobSq (U.transpose * X * V) = frobSq X := by
  rw [frob_trace, frob_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have e : U.transpose * X * V * (V.transpose * (X.transpose * U)) =
      U.transpose * (X * X.transpose) * U := by
    calc
      _ = U.transpose * X * (V * V.transpose) * X.transpose * U := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hu, Matrix.one_mul]

private theorem difference_entry (U V : Matrix ι ι ℝ) (m n : ι → ℝ)
    (hu : U.transpose * U = 1) (hv : V.transpose * V = 1) (i j : ι) :
    (U.transpose * (U * diagonal m * U.transpose - V * diagonal n * V.transpose) * V) i j =
      (m i - n j) * (U.transpose * V) i j := by
  have e₁ : U.transpose * (U * diagonal m * U.transpose) * V =
      diagonal m * (U.transpose * V) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc]
  have e₂ : U.transpose * (V * diagonal n * V.transpose) * V =
      (U.transpose * V) * diagonal n := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ V.transpose V, hv, Matrix.mul_one, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, e₁, e₂, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private theorem spectral_bound (U V : Matrix ι ι ℝ) (m n : ι → ℝ)
    (hu : U.transpose * U = 1) (hv : V.transpose * V = 1)
    (hu' : U * U.transpose = 1) (hv' : V * V.transpose = 1)
    (f : ℝ → ℝ) (C : ℝ) (hf : ∀ x y, |f x - f y| ≤ C * |x-y|) :
    frobSq (U * diagonal (fun i => f (m i)) * U.transpose -
      V * diagonal (fun i => f (n i)) * V.transpose) ≤
    C^2 * frobSq (U * diagonal m * U.transpose - V * diagonal n * V.transpose) := by
  rw [← rotate_two U V _ hu' hv',
    ← rotate_two U V (U * diagonal m * U.transpose - V * diagonal n * V.transpose) hu' hv']
  unfold frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [difference_entry U V _ _ hu hv, difference_entry U V _ _ hu hv,
    mul_pow, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := pow_le_pow_left₀ (abs_nonneg _) (hf (m i) (n j)) 2
  simpa only [mul_pow, sq_abs] using h

private theorem matrix_ofSymmetric (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    LinearMap.toMatrix' (ofSymmetric M hM ha hab).toLinearMap =
    basisMatrix M hM * diagonal (fun i => (Real.sqrt (clip a b (hM.eigenvalues i)))⁻¹) *
      (basisMatrix M hM).transpose := by
  have he (F R : Matrix ι ι ℝ) (hl : R * F = 1) (hr : F * R = 1) :
      (inversePair F R hl hr).toLinearMap = Matrix.toLin' F := by
    apply LinearMap.ext
    intro x
    rfl
  unfold ofSymmetric ofClip scaledBasis
  rw [he, LinearMap.toMatrix'_toLin']

/-- A global Frobenius stability bound valid at repeated eigenvalues and at
both endpoints of the clipping interval. -/
theorem fromMatrix_stable (M N : Matrix ι ι ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    frobSq (LinearMap.toMatrix' (fromMatrix M ha hab).toLinearMap -
      LinearMap.toMatrix' (fromMatrix N ha hab).toLinearMap) ≤
      (((Real.sqrt a)^3)⁻¹)^2 * frobSq (symmetrize M - symmetrize N) := by
  have hM := symmetrize_isHermitian M
  have hN := symmetrize_isHermitian N
  have h := spectral_bound (basisMatrix _ hM) (basisMatrix _ hN) hM.eigenvalues hN.eigenvalues
    (basis_left _ hM) (basis_left _ hN) (basis_right _ hM) (basis_right _ hN)
    (fun x => (Real.sqrt (clip a b x))⁻¹) _ (inv_sqrt_clip ha hab)
  rw [← diagonalization _ hM, ← diagonalization _ hN] at h
  unfold fromMatrix
  rw [matrix_ofSymmetric, matrix_ofSymmetric]
  exact h

theorem fromMatrix_continuous {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (i j : ι) :
    Continuous (fun M : ι → ι → ℝ =>
      LinearMap.toMatrix' (fromMatrix (Matrix.of M) ha hab).toLinearMap i j) := by
  rw [Metric.continuous_iff]
  intro N ε hε
  let g := fun M : ι → ι → ℝ =>
    (((Real.sqrt a)^3)⁻¹)^2 * frobSq (symmetrize (Matrix.of M) - symmetrize (Matrix.of N))
  have hg : Continuous g := by
    simp only [g, frobSq, symmetrize, Matrix.sub_apply, Matrix.of_apply]
    fun_prop
  have hzero : g N = 0 := by simp [g, frobSq]
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp hg N (ε^2) (pow_pos hε _)
  refine ⟨δ, hδ, ?_⟩
  intro M hM
  have hm : dist (g M) (g N) < ε^2 := hd M hM
  rw [Real.dist_eq, hzero, sub_zero] at hm
  let T := LinearMap.toMatrix' (fromMatrix (Matrix.of M) ha hab).toLinearMap -
    LinearMap.toMatrix' (fromMatrix (Matrix.of N) ha hab).toLinearMap
  have ht : (T i j)^2 < ε^2 := by
    calc
      _ ≤ ∑ k, (T i k)^2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ frobSq T :=
        Finset.single_le_sum (f := fun l => ∑ k, (T l k)^2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ g M := fromMatrix_stable _ _ ha hab
      _ < ε^2 := (le_abs_self _).trans_lt hm
  rw [Real.dist_eq]
  change |T i j| < ε
  nlinarith only [ht, hε, sq_abs (T i j)]

theorem fromMatrix_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Matrix ι ι ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : ∀ i j, Measurable (fun ω => M ω i j)) (i j : ι) :
    Measurable (fun ω => LinearMap.toMatrix' (fromMatrix (M ω) ha hab).toLinearMap i j) := by
  have hm : Measurable (fun ω i j => M ω i j) :=
    Measurable.of_eval fun i => Measurable.of_eval (hM i)
  exact (fromMatrix_continuous ha hab i j).measurable.comp hm

end GMM.Whitening

end

/-! ## Ordered -/
/-!
# Ordered decoder outputs

A fixed decoder position must be a measurable function of the observed
array and the retained indices. The random anchor, filtering, recentering,
scaling, and outer products are all handled here.
-/

noncomputable section

open MeasureTheory
open scoped Classical
namespace GMM.WellIID
open WarmStart Anchors

variable {ι Ω : Type*} [Fintype ι] {n m h : ℕ}

def BorelDecoder (f : Decoder n ι) : Prop :=
  ∀ (a R : ℝ) (j : ℕ), Measurable
    (fun z : (Fin n → V ι) × Finset (Fin n) => f z.1 z.2 a R j)

theorem keep_rows [MeasurableSpace Ω] (x : Ω → Fin n → V ι) (a : Ω → V ι) (B : ℝ)
    (hx : ∀ i, Measurable fun ω => x ω i) (ha : Measurable a) :
    Measurable (fun ω => retained (x ω) (a ω) B) := by
  let E := fun i => {ω | ‖x ω i - a ω‖ ≤ 2 * radius ι B}
  have he : (fun ω => retained (x ω) (a ω) B) = mask E := by
    funext ω
    ext i
    rw [mem_mask]
    simp [E,retained]
  rw [he]
  exact mask_measurable E fun i => measurableSet_le ((hx i).sub ha).norm measurable_const

theorem pick (t : Fin m) :
    Measurable (fun z : Visible ι n m => (process z).x ((process z).draw t)) :=
  by
    have hk : Measurable (fun z : Visible ι n m => (z.2 t, z.1.1)) :=
      ((measurable_pi_apply t).comp measurable_snd).prodMk measurable_fst.fst
    exact gaussian_row_measurable _ ((IKReduction.selectRow_measurable (I := Fin n) (ι := ι)).comp hk)

theorem position (r : Settings n m h ι) (hf : BorelDecoder r.means) (t : Fin m) (j : ℕ) :
    Measurable (fun z : Visible ι n m => perAnchor r (process z) t j) := by
  let x := fun z : Visible ι n m => (process z).x
  let a := fun z : Visible ι n m => x z ((process z).draw t)
  have ha : Measurable a := pick t
  have hx (i : Fin n) : Measurable (fun z => x z i) :=
    gaussian_row_measurable _ ((measurable_pi_apply i).comp measurable_fst.fst)
  have hz : Measurable (fun z => standardize (a z) (2*r.B) ∘ x z) :=
    Measurable.of_eval fun i => (measurable_const (a := (2*r.B)⁻¹)).smul ((hx i).sub ha)
  have hu := (hf r.a (Real.sqrt (Fintype.card ι)) j).comp
    (hz.prodMk (keep_rows x a r.B hx ha))
  exact ha.add ((measurable_const (a := 2*r.B)).smul hu)

theorem mean_measurable (r : Settings n m h ι) (hf : BorelDecoder r.means)
    (j : Fin (meanSize r)) (i : ι) :
    Measurable (fun z : Visible ι n m => meanCandidate r (process z) j i) := by
  unfold meanCandidate
  cases index r j with
  | none => exact measurable_const
  | some u =>
    have hc : Continuous (fun x : V ι => x i) := by fun_prop
    exact hc.measurable.comp (position r hf u.1 u.2.val)

theorem raw_measurable (r : Settings n m h ι) (hf : BorelDecoder r.matrices)
    (j : Fin (covSize r)) :
    Measurable (fun z : Visible ι n m => rawCov r (process z) j) := by
  have hx (i : Fin n) : Measurable (fun z : Visible ι n m => lifted (process z) i) :=
    lifted_row_measurable _ _ ((measurable_pi_apply i).comp measurable_fst.snd.fst)
      ((measurable_pi_apply i).comp measurable_fst.snd.snd)
  have hz : Measurable (fun z : Visible ι n m => standardize 0 r.D ∘ lifted (process z)) :=
    Measurable.of_eval fun i => (measurable_const (a := r.D⁻¹)).smul ((hx i).sub (measurable_const (a := (0 : V (ι × ι)))))
  have hu := (hf r.c r.R j.val).comp (hz.prodMk (measurable_const (a := Finset.univ)))
  exact (measurable_const (a := (0 : V (ι × ι)))).add ((measurable_const (a := r.D)).smul hu)

end GMM.WellIID

end

/-! ## Final -/
/-! # Theorem 1.5 with only the two ordered decoder contracts -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace GMM.WellIID
open SampleSplit WarmStart IID Anchors
variable {ι I : Type*} {n m h : ℕ} [Fintype ι] [DecidableEq ι]

theorem regular_of_decoders (r : Settings n m h ι)
    (hf : BorelDecoder r.means) (hg : BorelDecoder r.matrices) : Regular r := by
  constructor
  · intro j i k
    refine Whitening.fromMatrix_measurable
      (fun z : Visible ι n m => unvec (rawCov r (process z) j.2)) r.hα r.hβ ?_ i k
    intro s t
    have hc : Continuous (fun x : V (ι × ι) => x (s,t)) := by fun_prop
    exact hc.measurable.comp (raw_measurable r hg j.2)
  · exact fun j i => mean_measurable r hf j.1 i

variable [Nonempty ι] [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NeZero n] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2400000 in
/-- Reduction of an arbitrary well-conditioned GMM with weights at least
p.w. Both KS contracts are used at the unit scale. All other estimates of
moments and all sample events are derived from the actual product laws. -/
theorem fit_from_decoders (p : Plan ι n m h) (hC : 4 ≤ p.C)
    (hmin : ∀ i, p.w ≤ w i)
    (hband : ∀ i, WellConditioned.InBand (WellConditioned.covariance (A i)) p.α p.β)
    (hf : BorelDecoder p.means) (hg : BorelDecoder p.matrices)
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    let q := GaussianLearner.targetDensity w hw hsum A μ
    let r := p.config
    let b := repeats p.w δ
    let D := WellConditioned.degree ε (r.β/r.α) r.H
    let s := GaussianLearner.sampleCount (J := Fin b × Slots r) (ι := ι) D ε (δ/2)
    let train := iid b (trialLaw n m q.toMeasure)
    let fresh := iid s q.toMeasure
    (train.prod fresh).real (failureEvent q (build (l := b) r) D ε hε hε1
      (fun i : Fin s => fun z : Fin s → ι → ℝ => z i)) ≤ δ := by
  exact fit w hw hsum A μ p hC hmin hband (regular_of_decoders p.config hf hg)
    ε δ hε hε1 hδ

end GMM.WellIID

end

/-! ## SharpKL -/
/-!
# Sharp physical covariance bound for Gaussian KL (Claim A.7)

Use the eigenbases of the two covariance matrices separately. The squared
overlaps of their columns form a doubly stochastic matrix. The same weights
expand both the covariance part of KL and the squared Frobenius distance.
Consequently a scalar second-order estimate suffices, even when the two
covariance matrices do not commute.
-/

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace GMM.SharpKL
open WellConditioned RelativeGaussian

/-- The error in linearizing minus log at y, for x and y at least α. -/
theorem scalar {α x y : ℝ} (hα : 0 < α) (hx : α ≤ x) (hy : α ≤ y) :
    x / y - 1 - (Real.log x - Real.log y) ≤ (x - y) ^ 2 / (2 * α ^ 2) := by
  have hy0 := hα.trans_le hy
  let f (t : ℝ) := (t - y) ^ 2 - 2 * α ^ 2 * (t / y - 1 - (Real.log t - Real.log y))
  have hd (t : ℝ) (ht : α ≤ t) :
      HasDerivAt f (2 * (t - y) * (1 - α ^ 2 / (t * y))) t := by
    have ht0 := hα.trans_le ht
    have hh := (((hasDerivAt_id' t).sub_const y).pow 2).sub
      (((((hasDerivAt_id' t).div_const y).sub_const 1).sub
        ((Real.hasDerivAt_log ht0.ne').sub_const (Real.log y))).const_mul (2 * α ^ 2))
    convert hh using 1
    field_simp
    ring
  have hp (t : ℝ) (ht : α ≤ t) : 0 ≤ 1 - α ^ 2 / (t * y) := by
    have ht0 := hα.trans_le ht
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < t * y), one_mul, sq]
    exact mul_le_mul ht hy hα.le ht0.le
  have hmin : f y ≤ f x := by
    rcases le_total y x with h | h
    · have hg : MonotoneOn f (Set.Ici y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici y)
        · exact fun t ht => (hd t (hy.trans ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (hd t (hy.trans (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : y ≤ t := interior_subset ht
          rw [(hd t (hy.trans ht')).deriv]
          exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht')) (hp t (hy.trans ht'))
      exact hg (show y ∈ Set.Ici y from le_rfl) h h
    · have hg : AntitoneOn f (Set.Icc α y) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc α y)
        · exact fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
        · exact fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc α y := interior_subset ht
          rw [(hd t ht'.1).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ht'.2)) (hp t ht'.1)
      exact hg ⟨hx,h⟩ ⟨hy,le_rfl⟩ h
  have hz : f y = 0 := by simp [f, hy0.ne']
  rw [hz] at hmin
  dsimp only [f] at hmin
  rw [le_div_iff₀ (by positivity : 0 < 2 * α ^ 2)]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem get_basis (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) {α β : ℝ}
    (hb : InBand Q α β) :
    ∃ (U : Matrix ι ι ℝ) (q : ι → ℝ), U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      Q = U * diagonal q * U.transpose ∧ (∀ i, α ≤ q i) ∧
      Real.log Q.det = ∑ i, Real.log (q i) := by
  let U : Matrix ι ι ℝ := hQ.isHermitian.eigenvectorUnitary
  have hs : U.transpose = star U := by simp [Matrix.star_eq_conjTranspose]
  refine ⟨U, hQ.isHermitian.eigenvalues, ?_, ?_, ?_,
    fun i => (eigen_bounds Q hQ α β hb i).1, ?_⟩
  · rw [hs]
    exact Unitary.coe_star_mul_self hQ.isHermitian.eigenvectorUnitary
  · rw [hs]
    simpa only [U, Unitary.coe_star] using Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
  · rw [hs]
    simpa only [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using hQ.isHermitian.spectral_theorem
  · have hdet : Q.det = ∏ i, hQ.isHermitian.eigenvalues i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hQ.isHermitian.det_eq_prod_eigenvalues
    rw [hdet, Real.log_prod]
    exact fun i _ => (hQ.eigenvalues_pos i).ne'

private theorem double_frob (U V M : Matrix ι ι ℝ)
    (hu : U * U.transpose = 1) (hv : V * V.transpose = 1) :
    frobSq (U.transpose * M * V) = frobSq M := by
  rw [Clipping.frob_trace, Clipping.frob_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have e : U.transpose * M * V * (V.transpose * (M.transpose * U)) =
      U.transpose * (M * M.transpose) * U := by
    calc
      _ = U.transpose * M * (V * V.transpose) * M.transpose * U := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hu, Matrix.one_mul]

private theorem overlap_frob (Q S U V : Matrix ι ι ℝ) (q s : ι → ℝ)
    (hu : U * U.transpose = 1) (hv : V * V.transpose = 1)
    (hQ : U.transpose * Q = diagonal q * U.transpose)
    (hS : S * V = V * diagonal s) :
    frobSq (Q - S) =
      ∑ i, ∑ j, (U.transpose * V) i j ^ 2 * (q i - s j) ^ 2 := by
  rw [← double_frob U V _ hu hv, Matrix.mul_sub, Matrix.sub_mul, hQ,
    Matrix.mul_assoc (diagonal q), Matrix.mul_assoc U.transpose S, hS,
    ← Matrix.mul_assoc U.transpose V]
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private theorem overlap_trace (Q S W U V : Matrix ι ι ℝ) (q s : ι → ℝ)
    (hu : U * U.transpose = 1) (hv : V * V.transpose = 1)
    (hQ : Q * U = U * diagonal q) (hS : S * V = V * diagonal s)
    (hs : ∀ j, 0 < s j) (hw : W * S * W.transpose = 1) :
    (W * Q * W.transpose).trace =
      ∑ i, ∑ j, (U.transpose * V) i j ^ 2 * (q i / s j) := by
  let P := W.transpose * W
  let X := U.transpose * V
  let Y := U.transpose * P * V
  have hp : P * S = 1 := by
    rw [show P = W.transpose * W from rfl, Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hw
  have hy : Y * diagonal s = X := by
    dsimp only [Y,X]
    rw [Matrix.mul_assoc _ V, ← hS, ← Matrix.mul_assoc _ S,
      Matrix.mul_assoc U.transpose P S, hp, Matrix.mul_one]
  have he (i j : ι) : Y i j = X i j / s j := by
    rw [eq_div_iff (hs j).ne']
    simpa only [Matrix.mul_diagonal] using congrArg (fun T : Matrix ι ι ℝ => T i j) hy
  have heq : (W * Q * W.transpose).trace = (Y * (V.transpose * Q * U)).trace := by
    dsimp only [Y]
    have hm : U.transpose * P * V * (V.transpose * Q * U) =
        U.transpose * (P * Q) * U := by
      calc
        _ = U.transpose * P * (V * V.transpose) * Q * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    calc
      _ = (P * Q).trace := Matrix.trace_mul_cycle W Q W.transpose
      _ = _ := by rw [hm, Matrix.trace_mul_cycle U.transpose (P * Q) U, hu, Matrix.one_mul]
  rw [heq, Matrix.mul_assoc V.transpose Q, hQ, ← Matrix.mul_assoc V.transpose U]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht : V.transpose * U = X.transpose := by
    rw [show X = U.transpose * V from rfl, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.mul_diagonal, he, ht, Matrix.transpose_apply]
  dsimp only [X]
  ring

private theorem weighted_decomposition (X : Matrix ι ι ℝ) (q s : ι → ℝ)
    (hl : X.transpose * X = 1) (hr : X * X.transpose = 1) :
    (∑ i, ∑ j, X i j ^ 2 * (q i / s j)) - (Fintype.card ι : ℝ) -
      ((∑ i, Real.log (q i)) - ∑ j, Real.log (s j)) =
      ∑ i, ∑ j, X i j ^ 2 * (q i / s j - 1 - (Real.log (q i) - Real.log (s j))) := by
  have ha (i : ι) : ∑ j, X i j ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two]
      using congrArg (fun M : Matrix ι ι ℝ => M i i) hr
  have hb (j : ι) : ∑ i, X i j ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two]
      using congrArg (fun M : Matrix ι ι ℝ => M j j) hl
  have hq : (∑ i, ∑ j, X i j ^ 2 * Real.log (q i)) = ∑ i, Real.log (q i) := by
    simp only [← Finset.sum_mul, ha, one_mul]
  have hs : (∑ i, ∑ j, X i j ^ 2 * Real.log (s j)) = ∑ j, Real.log (s j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hb, one_mul]
  have hc : (∑ i, ∑ j, X i j ^ 2) = (Fintype.card ι : ℝ) := by simp [ha]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hq, hs, hc]

private theorem log_det_relative (Q S W : Matrix ι ι ℝ) (hq : Q.PosDef) (hs : S.PosDef)
    (hw : W * S * W.transpose = 1) :
    Real.log (W * Q * W.transpose).det = Real.log Q.det - Real.log S.det := by
  have h := congrArg Matrix.det hw
  simp only [Matrix.det_mul, Matrix.det_one] at h
  have he : (W * Q * W.transpose).det * S.det = Q.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc
      _ = Q.det * (W.det * S.det * W.transpose.det) := by ring
      _ = _ := by rw [h, mul_one]
  rw [show (W * Q * W.transpose).det = Q.det / S.det from
    (eq_div_iff hs.det_pos.ne').mpr he, Real.log_div hq.det_pos.ne' hs.det_pos.ne']

/-- Physical covariance estimate for any whitening W of S. -/
theorem covariance_bound (Q S W : Matrix ι ι ℝ) {α β : ℝ}
    (hα : 0 < α) (hQ : Q.PosDef) (hS : S.PosDef)
    (hbQ : InBand Q α β) (hbS : InBand S α β) (hw : W * S * W.transpose = 1) :
    (W * Q * W.transpose).trace - (Fintype.card ι : ℝ) - Real.log (W * Q * W.transpose).det ≤
      frobSq (Q - S) / (2 * α ^ 2) := by
  obtain ⟨U,q,hu,hu',hq,hqα,hlogq⟩ := get_basis Q hQ hbQ
  obtain ⟨V,s,hv,hv',hs,hsα,hlogs⟩ := get_basis S hS hbS
  have hq1 : Q * U = U * diagonal q := by
    rw [hq, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hq2 : U.transpose * Q = diagonal q * U.transpose := by
    rw [hq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hs1 : S * V = V * diagonal s := by
    rw [hs, Matrix.mul_assoc, hv, Matrix.mul_one]
  have hl : (U.transpose * V).transpose * (U.transpose * V) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc V.transpose U, hu', Matrix.mul_one, hv]
  have hr : (U.transpose * V) * (U.transpose * V).transpose = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc U.transpose V, hv', Matrix.mul_one, hu]
  rw [log_det_relative Q S W hQ hS hw, hlogq, hlogs,
    overlap_trace Q S W U V q s hu' hv' hq1 hs1 (fun j => hα.trans_le (hsα j)) hw,
    weighted_decomposition _ q s hl hr, overlap_frob Q S U V q s hu' hv' hq2 hs1,
    Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (scalar hα (hqα i) (hsα j)) (sq_nonneg _)

private theorem covariance_pd (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : (covariance A).PosDef := by
  apply (RelativeBounds.relativeCovariance_posSemidef (whitening A.symm)).posDef_iff_det_ne_zero.mpr
  rw [relativeCovariance, Matrix.det_mul, Matrix.det_transpose, whitening, LinearMap.det_toMatrix']
  exact mul_ne_zero A.symm.isUnit_det'.ne_zero A.symm.isUnit_det'.ne_zero

/-- Claim A.7 with the physical errors and the exact constants. -/
theorem claim_A7 (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {α β vQ vμ : ℝ} (hα : 0 < α)
    (hA : InBand (covariance A) α β) (hB : InBand (covariance B) α β)
    (hF : frobSq (covariance A - covariance B) ≤ vQ ^ 2)
    (hU : (∑ i, (m i - n i) ^ 2) ≤ vμ ^ 2) :
    affineKL A B m n ≤ vQ ^ 2 / (4 * α ^ 2) + vμ ^ 2 / (2 * α) := by
  have hcov := (covariance_bound _ _ _ hα (covariance_pd A) (covariance_pd B)
    hA hB (whitening_covariance B)).trans (div_le_div_of_nonneg_right hF (by positivity))
  rw [← relativeCovariance_eq] at hcov
  have hmean : (∑ i, relativeOffset B m n i ^ 2) ≤ vμ ^ 2 / α := by
    rw [le_div_iff₀ hα, mul_comm]
    simpa only [whitening, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, Pi.sub_apply,
      relativeOffset] using ((whitening_norm_sq B hα hB (m - n)).trans hU)
  rw [affineKL_covariance_formula]
  refine (mul_le_mul_of_nonneg_left (add_le_add hcov hmean)
    (by norm_num : (0:ℝ) ≤ 1 / 2)).trans_eq ?_
  field_simp
  ring

/-- The same estimate for the log-density integral itself. -/
theorem claim_A7_integral (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {α β vQ vμ : ℝ} (hα : 0 < α)
    (hA : InBand (covariance A) α β) (hB : InBand (covariance B) α β)
    (hF : frobSq (covariance A - covariance B) ≤ vQ ^ 2)
    (hU : (∑ i, (m i - n i) ^ 2) ≤ vμ ^ 2) :
    (∫ x, AffineHermite.gaussianDensity A m x * affineLogRatio A B m n x) ≤
      vQ ^ 2 / (4 * α ^ 2) + vμ ^ 2 / (2 * α) := by
  rw [affineLogRatio_mean]
  exact claim_A7 A B m n hα hA hB hF hU

end GMM.SharpKL

end

/-! ## SharpMoment -/
/-!
# Sharp log-density moments for the crude estimates (Appendix A.1)

Claim A.8 follows from the exact quadratic Gaussian moment identity. We
retain the separate covariance and mean contributions through the mixture
contraction of Claim A.9. Combining with Claim A.7 gives Lemma A.6 with
explicit constants, even without the additive one.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GMM.SharpMoment
open WellConditioned RelativeGaussian RelativeBounds AffineHermite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem three_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
  nlinarith only [mul_nonneg ha hb, mul_nonneg (add_nonneg ha hb) hc]

/-- Squared form of Claim A.8, for arbitrary positive definite full covariances. -/
theorem claim_A8_sq (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {α β vQ vμ : ℝ} (hα : 0 < α) (hβ : α ≤ β) (hvQ : 0 ≤ vQ) (hvμ : 0 ≤ vμ)
    (hA : InBand (covariance A) α β) (hB : InBand (covariance B) α β)
    (hF : frobSq (covariance A - covariance B) ≤ vQ ^ 2)
    (hU : (∑ i, (m i - n i) ^ 2) ≤ vμ ^ 2) :
    (∫ x, gaussianDensity A m x * affineLogRatio A B m n x ^ 2) ≤
      (affineKL A B m n + vQ / (Real.sqrt 2 * α) +
        Real.sqrt (β / α) * (vμ / Real.sqrt α)) ^ 2 := by
  have hb : 0 < β := hα.trans_le hβ
  have hcov : covarianceErrorSq A B ≤ vQ ^ 2 / α ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < α ^ 2), mul_comm]
    exact (covariance_error_bound A B hα hB).trans hF
  have hmean : displacementSq B m n ≤ vμ ^ 2 / α := by
    rw [le_div_iff₀ hα, mul_comm]
    have h := whitening_norm_sq B hα hB (m - n)
    simpa only [WellConditioned.whitening, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe,
      Pi.sub_apply, displacementSq, relativeOffset] using (h.trans hU)
  have hs := eigen_bounds _ (relativeCovariance_posDef A B) _ _
    (relative_band A B hα hβ hA hB)
  have hlin := quadratic_le_of_eigenvalues_le _
    (relativeCovariance_posDef A B).isHermitian (β / α) (fun i => (hs i).2)
    (relativeOffset B m n)
  change _ ≤ (β / α) * displacementSq B m n at hlin
  have hK := affineKL_nonneg A B m n
  rw [affineLogRatio_second_moment_covariance]
  refine le_trans ?_ (three_sq hK (by positivity) (by positivity))
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hcov (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
      (by ring)
  · rw [mul_pow, div_pow, Real.sq_sqrt (show 0 ≤ β / α by positivity),
      Real.sq_sqrt hα.le]
    exact hlin.trans (mul_le_mul_of_nonneg_left hmean (by positivity))

/-- Claim A.8. The KL term remains the true divergence of the pair. -/
theorem claim_A8 (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {α β vQ vμ : ℝ} (hα : 0 < α) (hβ : α ≤ β) (hvQ : 0 ≤ vQ) (hvμ : 0 ≤ vμ)
    (hA : InBand (covariance A) α β) (hB : InBand (covariance B) α β)
    (hF : frobSq (covariance A - covariance B) ≤ vQ ^ 2)
    (hU : (∑ i, (m i - n i) ^ 2) ≤ vμ ^ 2) :
    Real.sqrt (∫ x, gaussianDensity A m x * affineLogRatio A B m n x ^ 2) ≤
      affineKL A B m n + vQ / (Real.sqrt 2 * α) +
        Real.sqrt (β / α) * (vμ / Real.sqrt α) := by
  have hK := affineKL_nonneg A B m n
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    claim_A8_sq A B m n hα hβ hvQ hvμ hA hB hF hU⟩

/-- Lemma A.6. The reference density is the mixture with the true weights
and each target component replaced by its matched crude estimate. The
matching need not be injective. -/
theorem lemma_A6 {I J : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : I → ι → ℝ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (n : J → ι → ℝ) (ref : I → J)
    {α β vQ vμ : ℝ} (hα : 0 < α) (hβ : α ≤ β) (hvQ : 0 ≤ vQ) (hvμ : 0 ≤ vμ)
    (hA : ∀ i, InBand (covariance (A i)) α β)
    (hB : ∀ i, InBand (covariance (B (ref i))) α β)
    (hF : ∀ i, frobSq (covariance (A i) - covariance (B (ref i))) ≤ vQ ^ 2)
    (hU : ∀ i, (∑ t, (m i t - n (ref i) t) ^ 2) ≤ vμ ^ 2) :
    let M := GaussianLearner.targetDensity w hw hsum A m
    let H := GaussianLearner.targetDensity w hw hsum (B ∘ ref) (n ∘ ref)
    Integrable (fun x => M x * LogMixture.positiveLog (M x / H x) ^ 2) ∧
      Real.sqrt (∫ x, M x * LogMixture.positiveLog (M x / H x) ^ 2) ≤
        vQ ^ 2 / (4 * α ^ 2) + vμ ^ 2 / (2 * α) + vQ / (Real.sqrt 2 * α) +
          Real.sqrt (β / α) * (vμ / Real.sqrt α) := by
  let g := fun i => gaussianDensity (A i) (m i)
  let h := fun i => gaussianDensity (B (ref i)) (n (ref i))
  let L := vQ ^ 2 / (4 * α ^ 2) + vμ ^ 2 / (2 * α) + vQ / (Real.sqrt 2 * α) +
    Real.sqrt (β / α) * (vμ / Real.sqrt α)
  have hL : 0 ≤ L := by unfold L; positivity
  have hint (i : I) := GaussianCertificates.positiveLog_moment_integrable
    (A i) (B (ref i)) (m i) (n (ref i))
  obtain ⟨hi, hl⟩ := LogMixture.mixture_positive_log_sq_integral w hw hsum g h
    (fun i => gaussianDensity_pos (A i) (m i))
    (fun i => gaussianDensity_pos (B (ref i)) (n (ref i))) hint
  refine ⟨hi, Real.sqrt_le_iff.mpr ⟨hL, hl.trans ?_⟩⟩
  have hsq (i : I) : (∫ x, g i x * LogMixture.positiveLog (g i x / h i x) ^ 2) ≤ L ^ 2 := by
    have hK := affineKL_nonneg (A i) (B (ref i)) (m i) (n (ref i))
    have hkl := SharpKL.claim_A7 (A i) (B (ref i)) (m i) (n (ref i))
      hα (hA i) (hB i) (hF i) (hU i)
    apply (integral_mono (hint i)
      (affineLogRatio_sq_integrable (A i) (B (ref i)) (m i) (n (ref i)))
      (fun x => mul_le_mul_of_nonneg_left (GaussianCertificates.positiveLog_sq_le_log_sq _)
        ((g i).nonneg x))).trans
    apply (claim_A8_sq (A i) (B (ref i)) (m i) (n (ref i)) hα hβ hvQ hvμ
      (hA i) (hB i) (hF i) (hU i)).trans
    exact (sq_le_sq₀ (by positivity) hL).mpr
      (add_le_add (add_le_add hkl le_rfl) le_rfl)
  calc
    _ ≤ ∑ i, w i * L ^ 2 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hsq i) (hw i)
    _ = L ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]

end GMM.SharpMoment

end

