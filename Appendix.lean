module

public import Theorems
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! ## SupportFloor -/
/-!
# The Hellinger-to-KL bound with arbitrary supports (Lemma A.10)

Finiteness of the positive log moment is expressed as support domination
and integrability. This excludes any use of the totalized real logarithm
at a vanishing denominator where the numerator is positive. The target
and the floor may both vanish. Keeping the mass correction `q - p`
inside the pointwise bound accounts for mass of `p` off the support of `q`.
-/

noncomputable section
open MeasureTheory

namespace GMM.Floor

private theorem tail_le {u v q d c : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hc : 0 ≤ c) (he : q * (1 - u) ^ 2 = d ^ 2) :
    q * (if u < 1 / 2 then c + v else 0) ≤
      4 * c * d ^ 2 + 2 * (d * (Real.sqrt q * v)) := by
  split_ifs with hu
  · have hm : q ≤ 4 * d ^ 2 := by
      have hl : 1 ≤ 4 * (1 - u) ^ 2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hl hq, he]
    have hs : Real.sqrt q ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hqv : q * v ≤ 2 * d * Real.sqrt q * v := by
      have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg q)
      rw [← sq, Real.sq_sqrt hq] at h
      exact mul_le_mul_of_nonneg_right h hv
    nlinarith only [hqv, mul_le_mul_of_nonneg_left hm hc]
  · rw [mul_zero]
    positivity

private theorem floor_pointwise {q p h b γ : ℝ}
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hh : 0 < q → 0 < h) (hb : 0 ≤ b)
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) :
    q * Real.log (q / ((1 - 2 * γ) * p + γ * h + γ * b)) ≤
      4 * γ * q + (q - p) +
      (5 + 4 * Real.log (1 / γ)) * |Real.sqrt q - Real.sqrt p| ^ 2 +
      2 * (|Real.sqrt q - Real.sqrt p| *
        (Real.sqrt q * max 0 (Real.log (q / h)))) := by
  have hc : 0 ≤ Real.log (1 / γ) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hγ.le (by linarith))
  rcases hq.eq_or_lt with he | hq'
  · subst q
    simp only [Real.sqrt_zero, zero_mul, mul_zero, zero_add, add_zero, zero_sub,
      abs_neg, sq_abs, Real.sq_sqrt hp]
    nlinarith [mul_nonneg hc hp]
  let u := Real.sqrt (p / q)
  let d := |Real.sqrt q - Real.sqrt p|
  have he : q * (1 - u) ^ 2 = d ^ 2 := by
    unfold d
    rw [sq_abs]
    exact weighted_root_ratio_error hp hq'
  have hs : q * u ^ 2 = p := weighted_root_ratio_sq hp hq'
  have hu := smooth_ratio_bounds hq' hp (hh hq') hb hγ hγ'
  have hm := mul_le_mul_of_nonneg_left (neg_log_le_good_bad hγ hγ' hu.1 hu.2) hq
  rw [← Real.log_inv, inv_div, mul_add] at hm
  have ht := tail_le hq (show 0 ≤ d from abs_nonneg _)
    (le_max_left 0 (Real.log (q / h))) hc he
  have hid : q * (4 * γ + 2 * (1 - u) + 4 * (1 - u) ^ 2) =
      4 * γ * q + (q - p) + 5 * d ^ 2 := by
    rw [← he, ← hs]
    ring
  apply hm.trans
  apply (add_le_add le_rfl ht).trans_eq
  rw [hid]
  dsimp only [d]
  ring

private theorem log_lower {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    -r ≤ q * Real.log (q / r) := by
  rcases hq.eq_or_lt with h | h
  · subst q
    rw [zero_mul]
    exact neg_nonpos.mpr hr
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_self (div_nonneg hr hq)) hq
  rw [mul_div_cancel₀ _ h.ne'] at hb
  rw [show q / r = (r / q)⁻¹ by rw [inv_div], Real.log_inv, mul_neg]
  exact neg_le_neg hb

/-- Lemma A.10. Support domination and the integrable weighted square
express the finite positive log moment, including when densities vanish. -/
theorem lemma_A10 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (q p h b : Density μ) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hdom : ∀ᵐ x ∂μ, 0 < q x → 0 < h x)
    (hlog : Integrable (fun x => q x * (max 0 (Real.log (q x / h x))) ^ 2) μ) :
    Integrable (fun x => q x * Real.log (q x / smooth γ p h b x)) μ ∧
    (∫ x, q x * Real.log (q x / smooth γ p h b x) ∂μ) ≤
      4 * γ + (5 + 4 * Real.log (1 / γ)) * Witness.hellingerSq q p +
        2 * Real.sqrt (Witness.hellingerSq q p) *
          Real.sqrt (∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ) := by
  let f := fun x => |Real.sqrt (q x) - Real.sqrt (p x)|
  let g := fun x => Real.sqrt (q x) * max 0 (Real.log (q x / h x))
  let c := 5 + 4 * Real.log (1 / γ)
  let r := smooth γ p h b
  let k := fun x => q x * Real.log (q x / r x)
  let t := fun x => 4 * γ * q x + (q x - p x) + c * f x ^ 2 + 2 * (f x * g x)
  have hf : MemLp f 2 μ := by
    simpa only [f, Real.norm_eq_abs, Pi.sub_apply] using
      ((Witness.sqrtDensity_memLp q).sub (Witness.sqrtDensity_memLp p)).norm
  have hg : MemLp g 2 μ := by
    have hm : AEStronglyMeasurable g μ :=
      (q.integrable.aemeasurable.sqrt.mul (aemeasurable_const.max
        (q.integrable.aemeasurable.div h.integrable.aemeasurable).log)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).mpr
    simpa only [g, mul_pow, Real.sq_sqrt (q.nonneg _)] using hlog
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hpq : Integrable (fun x => q x - p x) μ := q.integrable.sub p.integrable
  have hi : Integrable (fun x => 4 * γ * q x + (q x - p x)) μ :=
    (q.integrable.const_mul _).add hpq
  have hj : Integrable (fun x => 4 * γ * q x + (q x - p x) + c * f x ^ 2) μ :=
    hi.add (hf.integrable_sq.const_mul _)
  have ht : Integrable t μ := hj.add (hfg.const_mul _)
  have hr : Integrable r μ := smooth_integrable _ _ _ _
  have hup : ∀ᵐ x ∂μ, k x ≤ t x := by
    filter_upwards [hdom] with x hx
    exact floor_pointwise (q.nonneg x) (p.nonneg x) hx (b.nonneg x) hγ hγ'
  have hk : Integrable k μ := by
    have hm : AEStronglyMeasurable k μ :=
      (q.integrable.aemeasurable.mul
        (q.integrable.aemeasurable.div hr.aemeasurable).log).aestronglyMeasurable
    apply (ht.add (hr.const_mul 2)).mono' hm
    filter_upwards [hup] with x hx
    have hr0 : 0 ≤ r x := smooth_nonneg hγ.le (by linarith)
      p.nonneg h.nonneg b.nonneg x
    have hl : -r x ≤ k x := log_lower (q.nonneg x) hr0
    rw [Real.norm_eq_abs, abs_le]
    change -(t x + 2 * r x) ≤ k x ∧ k x ≤ t x + 2 * r x
    constructor <;> linarith
  have hnormf : ‖hf.toLp f‖ ^ 2 = Witness.hellingerSq q p := by
    rw [SquareRoot.norm_toLp_sq_eq_integral hf]
    simp only [f, sq_abs, Witness.hellingerSq]
  have hnormg : ‖hg.toLp g‖ ^ 2 = ∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ := by
    rw [SquareRoot.norm_toLp_sq_eq_integral hg]
    simp only [g, mul_pow, Real.sq_sqrt (q.nonneg _)]
  refine ⟨hk, (integral_mono_ae hk ht hup).trans ?_⟩
  unfold t
  rw [integral_add hj (hfg.const_mul 2), integral_add hi (hf.integrable_sq.const_mul c),
    integral_add (q.integrable.const_mul _) hpq, integral_sub q.integrable p.integrable]
  simp only [integral_const_mul, q.mass_one, p.mass_one, mul_one, sub_self, add_zero]
  rw [← SquareRoot.norm_toLp_sq_eq_integral hf, ← hnormf, ← hnormg,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  dsimp only [c]
  linarith only [integral_mul_le_l2 hf hg]

end GMM.Floor

end

/-! ## SamplingCost -/
/-! # Explicit arithmetic budgets for Appendix B

One coordinate trial of degree n is charged n+1 recurrence steps, up to
a universal scale. Conditional on the block, a proposal uses d² affine
work, the coordinate recurrences, and a dense m-by-m quadratic form.
A linear scan suffices to choose a block.
-/
noncomputable section
open scoped BigOperators
namespace GMM.SamplingCost
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Sum of the exact coordinate trial means times their recurrence lengths. -/
theorem coordinate_work {D : ℕ} (a : TensorHermite.Index ι D) :
    (∑ i, (3 * ((TensorHermite.degrees a i : ℝ) + 1)) *
      ((TensorHermite.degrees a i : ℝ) + 1)) ≤
      3 * (((D : ℝ) + 1)^2 + Fintype.card ι) := by
  let f := fun i => (TensorHermite.degrees a i : ℝ)
  have hd : ∑ i, f i ≤ D := by unfold f; exact_mod_cast TensorHermite.total_degree_le a
  have hs : ∑ i, f i ^ 2 ≤ (D:ℝ)^2 := by
    calc
      _ ≤ ∑ i, f i * D := by
        apply Finset.sum_le_sum
        intro i _
        rw [sq]
        have hnon (j) : 0 ≤ f j := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left
          ((Finset.single_le_sum (f := f) (fun j _ => hnon j) (Finset.mem_univ i)).trans hd)
          (hnon i)
      _ ≤ _ := by rw [← Finset.sum_mul, sq]; exact mul_le_mul_of_nonneg_right hd (by positivity)
  calc
    _ = ∑ i, (3 * (f i)^2 + 6 * f i + 3) := by
      apply Finset.sum_congr rfl
      intro i _
      change (3 * (f i + 1)) * (f i + 1) = _
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith

def perTrial (d D m : ℝ) := d^2 + 3*((D+1)^2 + d) + m^2

/-- One block draw and m expected conditional trials. This bound uses no
factor J in the evaluation of a single conditional ratio. -/
theorem block_work [Nonempty ι] (D : ℕ) (J : ℝ) (hJ : 1 ≤ J) :
    let d := (Fintype.card ι : ℝ)
    let m := (Fintype.card (TensorHermite.Index ι D) : ℝ)
    J + m * perTrial d D m ≤ 9 * J * (d+1)^(3*(D+1)) := by
  intro d m
  let q := d+1
  let B := q^(D+1)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hq' : 1 ≤ q := by linarith
  have hb : 1 ≤ B := one_le_pow₀ hq'
  have hD : (D:ℝ)+1 ≤ B := by
    have ht : (D:ℝ)+1 ≤ 2^D := by exact_mod_cast (Nat.lt_two_pow_self (n := D))
    exact ht.trans ((pow_le_pow_left₀ (by norm_num) hq _).trans
      (pow_le_pow_right₀ hq' (Nat.le_succ D)))
  have hdb : d ≤ B :=
    (le_add_of_nonneg_right zero_le_one).trans
      (show q ≤ q^(D+1) from by simpa using
        (pow_le_pow_right₀ hq' (show 1 ≤ D+1 by omega)))
  have hm : m ≤ B := (Complexity.feature_bound (ι := ι) D).trans
    (pow_le_pow_right₀ hq' (Nat.le_succ D))
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hp : perTrial d D m ≤ 8 * B^2 := by
    unfold perTrial
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ d) hdb 2
    have h2 := pow_le_pow_left₀ (by positivity) hD 2
    have h3 := pow_le_pow_left₀ hm0 hm 2
    nlinarith
  have hbig : 1 ≤ B^3 := one_le_pow₀ hb
  calc
    _ ≤ J * B^3 + B * (8 * B^2) :=
      add_le_add (le_mul_of_one_le_right (by linarith) hbig)
        ((mul_le_mul_of_nonneg_left hp hm0).trans
          (mul_le_mul_of_nonneg_right hm (by positivity)))
    _ ≤ 9 * J * B^3 := by nlinarith only [mul_le_mul_of_nonneg_right hJ (by linarith : 0 ≤ B^3)]
    _ = _ := by rw [Nat.mul_comm 3, pow_mul]

end GMM.SamplingCost

end

/-! ## Wald -/
/-!
# Expected random cost of the rejection sampler

Reaching trial n depends only on the preceding trials. The entire law of
the nth trial, restricted to paths reaching it, is its usual law times the
probability of reaching it. Thus the cost can depend on every coordinate
of the current trial, including the acceptance decision.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace GMM.Wald
open FirstAccepted RejectionProcess

variable {Ω D : Type*}

/-- The nth trial is performed exactly when all earlier trials have failed. -/
def reaches (Y : ℕ → Ω → D) (A : Set D) (n : ℕ) : Set Ω :=
  {ω | ∀ k < n, ω ∉ success Y A k}

/-- Sum of the costs actually incurred, including the accepting trial. -/
def total (Y : ℕ → Ω → D) (A : Set D) (c : D → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (firstSuccessIndex (success Y A) ω + 1), c (Y n ω)

theorem total_eq_tsum (Y : ℕ → Ω → D) (A : Set D) (c : D → ℝ≥0∞) (ω : Ω)
    (h : ω ∈ ⋃ n, success Y A n) :
    total Y A c ω = ∑' n, (reaches Y A n).indicator (fun u => c (Y n u)) ω := by
  classical
  have he : ∃ n, ω ∈ success Y A n := Set.mem_iUnion.mp h
  let i := Nat.find he
  have hi : firstSuccessIndex (success Y A) ω = i := by simp [firstSuccessIndex, he, i]
  have hr (n : ℕ) : ω ∈ reaches Y A n ↔ n ∈ Finset.range (i+1) := by
    rw [Finset.mem_range]
    constructor
    · intro hh
      by_contra hni
      exact hh i (by omega) (Nat.find_spec he)
    · intro hn k hk
      exact Nat.find_min he (show k < i by omega)
  unfold total
  rw [hi]
  symm
  calc
    _ = ∑ n ∈ Finset.range (i+1), (reaches Y A n).indicator (fun u => c (Y n u)) ω :=
      tsum_eq_sum (fun n hn => Set.indicator_of_notMem (mt (hr n).mp hn) _)
    _ = _ := Finset.sum_congr rfl fun n hn => Set.indicator_of_mem ((hr n).mpr hn) _

variable [MeasurableSpace Ω] [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P]

theorem reaches_measurable (Y : ℕ → Ω → D) (A : Set D) (hm : ∀ i, Measurable (Y i))
    (ha : MeasurableSet A) (n : ℕ) : MeasurableSet (reaches Y A n) := by
  have he : reaches Y A n = ⋂ k, ⋂ (_ : k < n), (success Y A k)ᶜ := by
    ext ω
    simp only [reaches, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hm k ha).compl

/-- The subprobability law of an entire trial on paths that reach it. -/
theorem trial_on_reaching (Y : ℕ → Ω → D) (A : Set D)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (ha : MeasurableSet A)
    (μ : Measure D) (hlaw : ∀ i, P.map (Y i) = μ) (n : ℕ) :
    (P.restrict (reaches Y A n)).map (Y n) = (1 - μ A)^n • μ := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (hm n) hS, Measure.restrict_apply (hm n hS),
    Measure.smul_apply, smul_eq_mul]
  let f : ℕ → Set Ω := fun k => if k = n then Y k ⁻¹' S else (success Y A k)ᶜ
  have he : Y n ⁻¹' S ∩ reaches Y A n = ⋂ k ∈ Finset.range (n+1), f k := by
    ext ω
    simp only [reaches, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨hh, hprev⟩ k hk
      unfold f
      by_cases hkn : k = n
      · subst k
        rw [ite_eq_left rfl]
        exact hh
      · rw [ite_eq_right hkn]
        exact hprev k (by omega)
    · intro hall
      constructor
      · simpa only [f, ite_eq_left rfl] using hall n (by omega)
      · intro k hk
        simpa only [f, ite_eq_right (show k ≠ n by omega), Set.mem_compl_iff] using
          hall k (by omega)
  have hgen : ∀ k ∈ Finset.range (n+1),
      MeasurableSet[MeasurableSpace.comap (Y k) (inferInstance : MeasurableSpace D)] (f k) := by
    intro k _
    unfold f
    split_ifs
    · exact ⟨S, hS, rfl⟩
    · exact ⟨Aᶜ, ha.compl, rfl⟩
  have hind := hi.iIndep
  rw [iIndep_iff] at hind
  have hf : P (⋂ k ∈ Finset.range (n+1), f k) =
      ∏ k ∈ Finset.range (n+1), P (f k) := hind _ hgen
  have hprod : (∏ k ∈ Finset.range n, P (f k)) = (1 - μ A)^n := by
    calc
      _ = ∏ _k ∈ Finset.range n, (1 - μ A) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hp : P (success Y A k) = μ A := by
          rw [success, ← Measure.map_apply (hm k) ha, hlaw]
        unfold f
        rw [ite_eq_right (Finset.mem_range.mp hk).ne,
          prob_compl_eq_one_sub (show MeasurableSet (success Y A k) from hm k ha), hp]
      _ = _ := by simp
  rw [he, hf, Finset.prod_range_succ, hprod]
  unfold f
  rw [ite_eq_left rfl, ← Measure.map_apply (hm n) hS, hlaw]

/-- Summing the reach probabilities also covers certain acceptance on the
first trial. -/
theorem geometric (M : ℝ) (hM : 1 ≤ M) :
    (∑' n : ℕ, (1 - ENNReal.ofReal (M⁻¹))^n) = ENNReal.ofReal M := by
  have hp : ENNReal.ofReal (M⁻¹) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hM)
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hp,
    ENNReal.ofReal_inv_of_pos (zero_lt_one.trans_le hM), inv_inv]

/-- Wald's identity for a nonnegative, measurable per-trial cost. The cost
need not be integrable or independent of success within a trial. -/
theorem expected (Y : ℕ → Ω → D) (A : Set D) (c : D → ℝ≥0∞)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (ha : MeasurableSet A)
    (hc : Measurable c) (μ : Measure D) (hlaw : ∀ i, P.map (Y i) = μ)
    (M : ℝ) (hM : 1 ≤ M) (hp : μ A = ENNReal.ofReal (M⁻¹)) :
    (∫⁻ ω, total Y A c ω ∂P) = ENNReal.ofReal M * ∫⁻ z, c z ∂μ := by
  have hb : ∀ n, MeasurableSet (success Y A n) := fun n => hm n ha
  have hbi := independent Y A hi ha
  have hprob (n : ℕ) : P (success Y A n) = ENNReal.ofReal (M⁻¹) := by
    rw [success, ← Measure.map_apply (hm n) ha, hlaw, hp]
  have hterm : ∀ᵐ ω ∂P, ω ∈ ⋃ n, success Y A n := by
    rw [ae_iff]
    change P (⋃ n, success Y A n)ᶜ = 0
    rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hb),
      eventual_success_probability_one P _ hb hbi M hM hprob, tsub_self]
  let f := fun n => (reaches Y A n).indicator (fun ω => c (Y n ω))
  have hf (n : ℕ) : Measurable (f n) :=
    (hc.comp (hm n)).indicator (reaches_measurable Y A hm ha n)
  have he (n : ℕ) : (∫⁻ ω, f n ω ∂P) =
      (1 - ENNReal.ofReal (M⁻¹))^n * ∫⁻ z, c z ∂μ := by
    unfold f
    rw [lintegral_indicator (reaches_measurable Y A hm ha n), ← lintegral_map hc (hm n),
      trial_on_reaching Y A hi hm ha μ hlaw n, lintegral_smul_measure, smul_eq_mul, hp]
  calc
    _ = ∫⁻ ω, ∑' n, f n ω ∂P :=
      lintegral_congr_ae (hterm.mono fun ω hω => total_eq_tsum Y A c ω hω)
    _ = ∑' n, ∫⁻ ω, f n ω ∂P := lintegral_tsum (fun n => (hf n).aemeasurable)
    _ = ∑' n : ℕ, (1 - ENNReal.ofReal (M⁻¹))^n * ∫⁻ z, c z ∂μ :=
      tsum_congr he
    _ = _ := by rw [ENNReal.tsum_mul_right, geometric M hM]

open UniformTrial

/-- Each trial may contain the whole computation used to generate its
proposal. Only the pair consisting of the proposal and the uniform coin
is revealed to the acceptance test. The cost can use the full trial. -/
theorem uniform {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (q b : Density ν) (M : ℝ) (hM : 1 ≤ M) (hb : ∀ x, 0 < b x)
    (hbound : ∀ x, q x ≤ M * b x)
    (Y : ℕ → Ω → D) (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (μ : Measure D) (hlaw : ∀ i, P.map (Y i) = μ)
    (reveal : D → X × ℝ) (hr : MeasurePreserving reveal μ (b.toMeasure.prod coin))
    (c : D → ℝ≥0∞) (hc : Measurable c) :
    (∫⁻ ω, total Y (reveal ⁻¹' test q b M) c ω ∂P) =
      ENNReal.ofReal M * ∫⁻ z, c z ∂μ := by
  refine expected Y _ c hi hm (hr.measurable (measurable_test q b M)) hc μ hlaw M hM ?_
  rw [hr.measure_preimage (measurable_test q b M).nullMeasurableSet]
  have hM0 := zero_lt_one.trans_le hM
  have ht := Rejection.acceptance_bounds q b hM0 hb hbound
  have he := one_draw q b M ht Set.univ MeasurableSet.univ
  rw [Rejection.acceptedMeasure_eq q b hM0 hb, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one, Set.preimage_univ, Set.inter_univ] at he
  exact he

end GMM.Wald

end

/-! ## BlockSampler -/
/-!
# Sampling a fitted PSD model one block at a time

Select one block using the exact integrated masses of the smoothed
summands. Keep that block fixed throughout rejection sampling. Every
conditional envelope costs exactly the feature dimension in expectation,
including when the selected PSD block has trace zero.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace GMM.BlockSampler

open FirstAccepted RejectionProcess UniformTrial

variable {X J N : Type*} [MeasurableSpace X] [Fintype J] [Fintype N]
    {μ : Measure X}

def weight (A : Feasible J N) (γ : ℝ) (j : J) : ℝ :=
  (1 - γ) * (A.block j).trace + γ / (Fintype.card J : ℝ)

theorem weight_pos [Nonempty J] (A : Feasible J N) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) (j : J) : 0 < weight A γ j :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (A.psd j).trace_nonneg)
    (div_pos hγ (Nat.cast_pos.mpr Fintype.card_pos))

theorem weight_sum [Nonempty J] (A : Feasible J N) (γ : ℝ) : ∑ j, weight A γ j = 1 := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold weight
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, A.total_trace,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

variable [DecidableEq N] [Nonempty N] (R : OrthonormalReferences μ J N)

/-- For a fixed block the proposal is the uniform mixture of the feature squares. -/
def proposal (j : J) : Density μ where
  toFun x := (Fintype.card N : ℝ)⁻¹ * PSD.component (R.reference j) (R.feature j) 1 x
  nonneg x := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (PSD.component_nonneg (R.reference j).nonneg Matrix.PosSemidef.one x)
  integrable := (PSD.component_integrable μ _ _ 1 (R.products_integrable j)).const_mul _
  mass_one := by
    rw [integral_const_mul, PSD.integral_component_eq_trace μ _ _ 1
      (R.products_integrable j) (R.orthonormal j), Matrix.trace_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem proposal_formula (j : J) (x : X) :
    proposal R j x = (Fintype.card N : ℝ)⁻¹ *
      (R.reference j x * ∑ a, R.feature j x a ^ 2) := by
  simp only [proposal, PSD.component, PSD.quadratic_one]

theorem proposal_scaled (j : J) (x : X) :
    (Fintype.card N : ℝ) * proposal R j x =
      R.reference j x * ∑ a, R.feature j x a ^ 2 := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [proposal_formula, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]

theorem proposal_pos (href : ∀ j x, 0 < R.reference j x) (j : J) (x : X) :
    0 < proposal R j x := by
  rw [proposal_formula]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (mul_pos (href j x) (zero_lt_one.trans_le (R.one_le_feature_sq_sum j x)))

variable (A : Feasible J N) (γ : ℝ)

def summand (j : J) (x : X) : ℝ :=
  (1 - 2 * γ) * PSD.component (R.reference j) (R.feature j) (A.block j) x +
  (γ * (A.block j).trace) * R.reference j x +
  (γ / (Fintype.card J : ℝ)) * proposal R j x

theorem summand_integrable (j : J) : Integrable (summand R A γ j) μ :=
  (((PSD.component_integrable μ _ _ (A.block j) (R.products_integrable j)).const_mul
    (1 - 2 * γ)).add ((R.reference j).integrable.const_mul
      (γ * (A.block j).trace))).add ((proposal R j).integrable.const_mul _)

theorem summand_mass (j : J) : (∫ x, summand R A γ j x ∂μ) = weight A γ j := by
  have hr := (PSD.component_integrable μ _ _ (A.block j) (R.products_integrable j)).const_mul
    (1 - 2 * γ)
  have hh := (R.reference j).integrable.const_mul (γ * (A.block j).trace)
  have hb := (proposal R j).integrable.const_mul (γ / (Fintype.card J : ℝ))
  have ha := integral_add (hr.add hh) hb
  simp only [Pi.add_apply] at ha
  unfold summand weight
  rw [ha, integral_add hr hh]
  simp only [integral_const_mul, (R.reference j).mass_one, (proposal R j).mass_one,
    PSD.integral_component_eq_trace μ _ _ (A.block j) (R.products_integrable j) (R.orthonormal j)]
  ring

variable [Nonempty J] (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)

def target (j : J) : Density μ where
  toFun x := (weight A γ j)⁻¹ * summand R A γ j x
  nonneg x := by
    have hw := weight_pos A hγ hγ' j
    exact mul_nonneg (inv_nonneg.mpr hw.le)
      (add_nonneg (add_nonneg (mul_nonneg (by linarith)
        (PSD.component_nonneg (R.reference j).nonneg (A.psd j) x))
        (mul_nonneg (mul_nonneg hγ.le (A.psd j).trace_nonneg) ((R.reference j).nonneg x)))
        (mul_nonneg (div_nonneg hγ.le (Nat.cast_nonneg _)) ((proposal R j).nonneg x)))
  integrable := (summand_integrable R A γ j).const_mul _
  mass_one := by
    rw [integral_const_mul, summand_mass]
    exact inv_mul_cancel₀ (weight_pos A hγ hγ' j).ne'

theorem target_scaled (j : J) (x : X) :
    weight A γ j * target R A γ hγ hγ' j x = summand R A γ j x := by
  change weight A γ j * ((weight A γ j)⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ (weight_pos A hγ hγ' j).ne', one_mul]

theorem decomposition (x : X) :
    R.fittedDensity A γ hγ.le hγ' x =
      ∑ j, weight A γ j * target R A γ hγ hγ' j x := by
  simp_rw [target_scaled]
  rw [R.fittedDensity_formula, PSD.background]
  simp only [PSD.density, PSD.referenceMixture, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [summand, proposal]
  rw [mul_inv_rev, div_eq_mul_inv]
  ring

theorem target_le (j : J) (x : X) :
    target R A γ hγ hγ' j x ≤ (Fintype.card N : ℝ) * proposal R j x := by
  have hN : (1 : ℝ) ≤ Fintype.card N := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card N))
  have hr : PSD.component (R.reference j) (R.feature j) (A.block j) x ≤
      (A.block j).trace * ((Fintype.card N : ℝ) * proposal R j x) := by
    rw [proposal_scaled, PSD.component, mul_left_comm (A.block j).trace]
    exact mul_le_mul_of_nonneg_left (PSD.quadratic_le_trace_mul (A.psd j) (R.feature j x))
      ((R.reference j).nonneg x)
  have hh : R.reference j x ≤ (Fintype.card N : ℝ) * proposal R j x := by
    rw [proposal_scaled]
    exact le_mul_of_one_le_right ((R.reference j).nonneg x) (R.one_le_feature_sq_sum j x)
  have hb : proposal R j x ≤ (Fintype.card N : ℝ) * proposal R j x :=
    le_mul_of_one_le_left ((proposal R j).nonneg x) hN
  refine le_of_mul_le_mul_left ?_ (weight_pos A hγ hγ' j)
  rw [target_scaled, summand]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 - 2 * γ by linarith))
    (mul_le_mul_of_nonneg_left hh (mul_nonneg hγ.le (A.psd j).trace_nonneg)))
    (mul_le_mul_of_nonneg_left hb (div_nonneg hγ.le (Nat.cast_nonneg (Fintype.card J))))).trans_eq ?_
  unfold weight
  ring


attribute [local instance] UniformTrial.coin_prob

/-- All randomness after the initial block choice is supplied by a stream of
proposals from that block and independent uniform coins. -/
def output (j : J) : Measure X :=
  (trials (proposal R j)).map
    (draw (target R A γ hγ hγ' j) (proposal R j) (Fintype.card N : ℝ) trial)

def successes (j : J) : ℕ → Set (ℕ → X × ℝ) :=
  success trial (test (target R A γ hγ hγ' j) (proposal R j) (Fintype.card N : ℝ))

def mean (j : J) : ℝ :=
  ∫ ω, (firstSuccessIndex (successes R A γ hγ hγ' j) ω : ℝ) + 1 ∂trials (proposal R j)

theorem conditional_law (href : ∀ j x, 0 < R.reference j x) (j : J) :
    trials (proposal R j) (⋃ i, successes R A γ hγ hγ' j i) = 1 ∧
    output R A γ hγ hγ' j = (target R A γ hγ hγ' j).toMeasure ∧
    mean R A γ hγ hγ' j = (Fintype.card N : ℝ) := by
  have hN : (1 : ℝ) ≤ Fintype.card N := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card N))
  have hb := proposal_pos R href j
  have ht := Rejection.acceptance_bounds (target R A γ hγ hγ' j) (proposal R j)
    (zero_lt_one.trans_le hN) hb (target_le R A γ hγ hγ' j)
  exact repeated (target R A γ hγ hγ' j) (proposal R j) _ hN hb ht trial
    (trials_independent (proposal R j)) (fun i => measurable_pi_apply i)
    (trial_law (proposal R j))

/-- The weighted output probabilities, including the initial random block
choice, agree with the requested probability distribution on every event. -/
theorem marginal_law (href : ∀ j x, 0 < R.reference j x)
    (s : Set X) (hs : MeasurableSet s) :
    (R.fittedDensity A γ hγ.le hγ').toMeasure.real s =
      ∑ j, weight A γ j * (output R A γ hγ hγ' j).real s := by
  rw [Proposal.density_real_apply _ hs]
  simp_rw [decomposition R A γ hγ hγ']
  rw [integral_finsetSum _ (fun j _ =>
    ((target R A γ hγ hγ' j).integrable.const_mul (weight A γ j)).integrableOn)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, (conditional_law R A γ hγ hγ' href j).2.1,
    Proposal.density_real_apply _ hs]

theorem expected_proposals (href : ∀ j x, 0 < R.reference j x) :
    (∑ j, weight A γ j * mean R A γ hγ hγ' j) = (Fintype.card N : ℝ) := by
  calc
    _ = ∑ j, weight A γ j * (Fintype.card N : ℝ) := by
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (weight A γ j * ·) (conditional_law R A γ hγ hγ' href j).2.2
    _ = _ := by rw [← Finset.sum_mul, weight_sum, one_mul]

/-- The block choice, conditional laws and unconditional guarantees together. -/
structure Guarantee (q : Density μ) : Prop where
  positive : ∀ j, 0 < weight A γ j
  normalized : ∑ j, weight A γ j = 1
  decomposition : ∀ x, q x = ∑ j, weight A γ j * target R A γ hγ hγ' j x
  envelope : ∀ j x, target R A γ hγ hγ' j x ≤ (Fintype.card N : ℝ) * proposal R j x
  conditional : ∀ j, trials (proposal R j) (⋃ i, successes R A γ hγ hγ' j i) = 1 ∧
    output R A γ hγ hγ' j = (target R A γ hγ hγ' j).toMeasure ∧
    mean R A γ hγ hγ' j = (Fintype.card N : ℝ)
  marginal : ∀ s, MeasurableSet s → q.toMeasure.real s =
      ∑ j, weight A γ j * (output R A γ hγ hγ' j).real s
  expected : (∑ j, weight A γ j * mean R A γ hγ hγ' j) = (Fintype.card N : ℝ)

theorem sampler (href : ∀ j x, 0 < R.reference j x) :
    Guarantee R A γ hγ hγ' (R.fittedDensity A γ hγ.le hγ') :=
  ⟨weight_pos A hγ hγ', weight_sum A γ, decomposition R A γ hγ hγ',
    target_le R A γ hγ hγ', conditional_law R A γ hγ hγ' href,
    marginal_law R A γ hγ hγ' href, expected_proposals R A γ hγ hγ' href⟩

set_option maxHeartbeats 1000000 in
/-- Claim B.1 with a conditional sampler for the actual learned density. -/
theorem learned {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
    (d : ℕ) (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ} (data : Fin s → ι → ℝ) (T : ℕ) :
    let R := AffineHermite.references J d B m
    let A := Learner.fittedParameter R ε hε hε1 data T
    Guarantee R A (Budget.gamma ε) (Budget.gamma_pos hε)
      ((Budget.gamma_le_quarter hε.le hε1).trans (by norm_num))
      (GaussianLearner.learnedDensity B m d ε hε hε1 data T) := by
  let R := AffineHermite.references J d B m
  exact sampler R (Learner.fittedParameter R ε hε hε1 data T) _ (Budget.gamma_pos hε)
    ((Budget.gamma_le_quarter hε.le hε1).trans (by norm_num))
    (fun j x => AffineHermite.gaussianDensity_pos (B j) (m j) x)

omit [Nonempty J] in
/-- After the block is fixed, draw a uniform multi-index, use the
independent tilted coordinates, then apply the inverse whitening map. -/
theorem proposal_law {ι : Type*} [Fintype ι] (d : ℕ)
    (B : J → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : J → ι → ℝ) (j : J)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    (proposal (AffineHermite.references J d B m) j).toMeasure.real s =
      (Fintype.card (TensorHermite.Index ι d) : ℝ)⁻¹ *
        ∑ a : TensorHermite.Index ι d,
          (Proposal.tensorDensity (TensorHermite.degrees a)).toMeasure.real
            ((AffineHermite.whitening (B j) (m j)).symm ⁻¹' s) := by
  have he (x : ι → ℝ) :
      proposal (AffineHermite.references J d B m) j x =
        (Fintype.card (TensorHermite.Index ι d) : ℝ)⁻¹ *
          ∑ a : TensorHermite.Index ι d,
            Proposal.component (B j) (m j) (TensorHermite.degrees a) x := by
    simp only [proposal_formula, AffineHermite.references, Proposal.component_eq, Finset.mul_sum]
  simp_rw [← Proposal.inverse_whitening_probability _ _ _ hs,
    Proposal.density_real_apply _ hs, he]
  rw [integral_const_mul, integral_finsetSum _ (fun a _ =>
    (Proposal.component (B j) (m j) (TensorHermite.degrees a)).integrable.integrableOn)]

end GMM.BlockSampler

end

/-! ## DegreeSum -/
/-!
# Transport of Hermite energy by total degree

Agreement of the cumulative squared coefficients through every degree
implies agreement with any nonnegative geometric degree weighting. Finite
sets of multi-indices are bounded in total degree, so the argument also
transfers genuine summability of the weighted family.
-/

noncomputable section
open scoped BigOperators

namespace GMM.DegreeSum
open TensorApproximation

variable {ι : Type*} [Fintype ι]

private theorem weighted_zero (f : (ι → ℕ) → ℝ) (ρ : ℝ) :
    (∑ a ∈ degreeIndices 0, ρ ^ (∑ i, a i) * f a ^ 2) =
      ∑ a ∈ degreeIndices 0, f a ^ 2 := by
  refine Finset.sum_congr rfl fun a ha => ?_
  have hz : (∑ i, a i) = 0 := Nat.eq_zero_of_le_zero ((mem_degreeIndices_iff 0 a).mp ha)
  rw [hz, pow_zero, one_mul]

private theorem weighted_step (f : (ι → ℕ) → ℝ) (ρ : ℝ) (D : ℕ) :
    (∑ a ∈ degreeIndices D, ρ ^ (∑ i, a i) * f a ^ 2) -
        ρ ^ (D+1) * (∑ a ∈ degreeIndices D, f a ^ 2) =
      (∑ a ∈ degreeIndices (D+1), ρ ^ (∑ i, a i) * f a ^ 2) -
        ρ ^ (D+1) * (∑ a ∈ degreeIndices (D+1), f a ^ 2) := by
  classical
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    exact (mem_degreeIndices_iff _ _).mpr
      (Nat.le_succ_of_le ((mem_degreeIndices_iff _ _).mp ha))
  · intro a ha hb
    rw [mem_degreeIndices_iff] at ha hb
    rw [show (∑ i, a i) = D + 1 by omega, sub_self]

theorem weighted_partial (f g : (ι → ℕ) → ℝ)
    (h : ∀ D, (∑ a ∈ degreeIndices D, f a ^ 2) = ∑ a ∈ degreeIndices D, g a ^ 2)
    (ρ : ℝ) (D : ℕ) :
    (∑ a ∈ degreeIndices D, ρ ^ (∑ i, a i) * f a ^ 2) =
      ∑ a ∈ degreeIndices D, ρ ^ (∑ i, a i) * g a ^ 2 := by
  induction D with
  | zero => rw [weighted_zero, weighted_zero, h]
  | succ D ih =>
    have hf := weighted_step f ρ D
    rw [h D, h (D+1), ih, weighted_step g ρ D] at hf
    linarith only [hf]

private theorem bound (f g : (ι → ℕ) → ℝ)
    (h : ∀ D, (∑ a ∈ degreeIndices D, f a ^ 2) = ∑ a ∈ degreeIndices D, g a ^ 2)
    {ρ E : ℝ} (hρ : 0 ≤ ρ)
    (hg : HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) * g a ^ 2) E)
    (s : Finset (ι → ℕ)) : (∑ a ∈ s, ρ ^ (∑ i, a i) * f a ^ 2) ≤ E := by
  classical
  let D := s.sup (fun a => ∑ i, a i)
  have hs : s ⊆ degreeIndices D := fun a ha =>
    (mem_degreeIndices_iff D a).mpr (Finset.le_sup (f := fun b => ∑ i, b i) ha)
  calc
    _ ≤ ∑ a ∈ degreeIndices D, ρ ^ (∑ i, a i) * f a ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
        mul_nonneg (pow_nonneg hρ _) (sq_nonneg _)
    _ = ∑ a ∈ degreeIndices D, ρ ^ (∑ i, a i) * g a ^ 2 := weighted_partial f g h ρ D
    _ ≤ E := by
      rw [← hg.tsum_eq]
      exact hg.summable.sum_le_tsum _ fun _ _ => mul_nonneg (pow_nonneg hρ _) (sq_nonneg _)

/-- Transfer the weighted series itself, including its convergence. -/
theorem weighted_hasSum (f g : (ι → ℕ) → ℝ)
    (h : ∀ D, (∑ a ∈ degreeIndices D, f a ^ 2) = ∑ a ∈ degreeIndices D, g a ^ 2)
    {ρ E : ℝ} (hρ : 0 ≤ ρ)
    (hg : HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) * g a ^ 2) E) :
    HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) * f a ^ 2) E := by
  have hn (u : (ι → ℕ) → ℝ) : 0 ≤ (fun a : ι → ℕ => ρ ^ (∑ i, a i) * u a ^ 2) :=
    fun _ => mul_nonneg (pow_nonneg hρ _) (sq_nonneg _)
  have hb := bound f g h hρ hg
  have hf := summable_of_sum_le (hn f) hb
  apply hf.hasSum_iff.mpr
  refine le_antisymm (Real.tsum_le_of_sum_le (hn f) hb) ?_
  exact hg.tsum_eq.symm.le.trans
    (Real.tsum_le_of_sum_le (hn g) (bound g f (fun D => (h D).symm) hρ hf.hasSum))

end GMM.DegreeSum

end

/-! ## RotatedEnergy -/
/-!
# The weighted Hermite series in the original coordinates

An arbitrary orthogonal change of variables preserves the squared coefficient
mass through every total degree. This follows from the polynomial span and
finite-dimensional orthonormality. Passing to the weighted series therefore
requires no completeness assumption in the rotated basis.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace GMM.RotatedEnergy

open TensorApproximation TensorHermite GaussianRotation GaussianDiagonalization
open RelativeGaussian GaussianEnergyNormalization

variable {ι : Type*} [Fintype ι]

private def poly (D : ℕ) (c : Index ι D → ℝ) (x : ι → ℝ) :=
  ∑ a, c a * tensor (degrees a) x

private theorem poly_square (D : ℕ) (c : Index ι D → ℝ) :
    (∫ x, poly D c x ^ 2 ∂(standardDensity (ι := ι)).toMeasure) = ∑ a, c a ^ 2 := by
  rw [Density.integral_toMeasure]
  have h := Witness.integral_weightedExpansion_sq
    (TensorHermite.standardReferences (ι := ι) Unit D) () c
  simp only [Witness.weightedExpansion, TensorHermite.standardReferences, mul_pow,
    Real.sq_sqrt (TensorHermite.standardDensity.nonneg _), Witness.energy, Witness.expansion] at h
  exact h

private theorem poly_pair (D : ℕ) (c : Index ι D → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (standardDensity (ι := ι)).toMeasure) :
    (∫ x, poly D c x * f x ∂(standardDensity (ι := ι)).toMeasure) =
      ∑ a, c a * coefficients f hf D a := by
  have hi (a : Index ι D) : Integrable (fun x => c a * (tensor (degrees a) x * f x))
      (standardDensity (ι := ι)).toMeasure :=
    ((tensor_memLp (degrees a)).integrable_mul hf).const_mul _
  simp only [poly, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun a _ => hi a)]
  simp only [integral_const_mul, coefficients, coefficient_eq_integral]

private theorem integral_rotate (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (ho : PreservesSquares O) (f : (ι → ℝ) → ℝ) :
    (∫ x, f (O x) ∂(standardDensity (ι := ι)).toMeasure) =
      ∫ x, f x ∂(standardDensity (ι := ι)).toMeasure := by
  rw [Density.integral_toMeasure, Density.integral_toMeasure]
  simpa only [standardDensity_invariant O ho] using
    integral_comp_rotation O ho (fun x => standardDensity x * f x)

/-- Rotating the degree-D projection of g gives a competing polynomial
for f. Its Gaussian squared norm and pairing with the target are unchanged. -/
private theorem mass_le (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (ho : PreservesSquares O)
    (f g : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (standardDensity (ι := ι)).toMeasure)
    (hg : MemLp g 2 (standardDensity (ι := ι)).toMeasure)
    (hfg : ∀ x, f x = g (O x)) (D : ℕ) :
    (∑ a, coefficients g hg D a ^ 2) ≤ ∑ a, coefficients f hf D a ^ 2 := by
  classical
  let c := coefficients g hg D
  obtain ⟨b,hb⟩ := HermitePolynomialSpan.linear_transform_expansion
    (LinearMap.toMatrix' O.toLinearMap) D c
  have hp (x : ι → ℝ) : poly D c (O x) = poly D b x := by
    simpa only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, poly] using hb x
  have hnorm : (∑ a, b a ^ 2) = ∑ a, c a ^ 2 := by
    rw [← poly_square D b, ← poly_square D c]
    simpa only [hp] using integral_rotate O ho (fun x => poly D c x ^ 2)
  have hpair : (∑ a, b a * coefficients f hf D a) = ∑ a, c a ^ 2 := by
    have hi := integral_rotate O ho (fun x => poly D c x * g x)
    simp only [hp, ← hfg] at hi
    rw [poly_pair D b f hf, poly_pair D c g hg] at hi
    simpa only [c, pow_two] using hi
  have h : 2 * (∑ a, b a * coefficients f hf D a) ≤
      (∑ a, b a ^ 2) + ∑ a, coefficients f hf D a ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => by
      nlinarith only [sq_nonneg (b a - coefficients f hf D a)]
  rw [hnorm, hpair] at h
  change (∑ a, c a ^ 2) ≤ _
  linarith

/-- The coefficient mass up to any total degree is rotation-invariant. -/
theorem cumulative_eq (O : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (ho : PreservesSquares O)
    (f g : (ι → ℝ) → ℝ)
    (hf : MemLp f 2 (standardDensity (ι := ι)).toMeasure)
    (hg : MemLp g 2 (standardDensity (ι := ι)).toMeasure)
    (hfg : ∀ x, f x = g (O x)) (D : ℕ) :
    (∑ a ∈ degreeIndices D, coefficient f hf a ^ 2) =
      ∑ a ∈ degreeIndices D, coefficient g hg a ^ 2 := by
  have hi : PreservesSquares O.symm := by
    intro x
    simpa only [LinearEquiv.apply_symm_apply] using (ho (O.symm x)).symm
  have hgf (x : ι → ℝ) : g x = f (O.symm x) := by
    rw [hfg, LinearEquiv.apply_symm_apply]
  simp only [degreeIndices, Finset.sum_map, Function.Embedding.coeFn_mk]
  exact le_antisymm (mass_le O.symm hi g f hg hf hgf D) (mass_le O ho f g hf hg hfg D)

variable [DecidableEq ι]

/-- The left side uses the coefficients in the original whitened coordinates.
Only the right side is evaluated in the eigenbasis. -/
theorem weighted_hasSum (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdom : ∀ i, |ρ * cayley (RelativeBounds.eigenvalues A B i)| < 1) :
    let b := relativeOffset B m n
    let q := AffineHermite.gaussianDensity (relativeWhitening A B) b
    let u := rotation A B b
    HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) *
      coefficient (fun x => Real.sqrt (q x / standardDensity x))
        (q.sqrt_ratio_memLp standardDensity standardDensity_pos) a ^ 2)
      (Real.exp (∑ i, (logEnergy ρ (RelativeBounds.eigenvalues A B i) (u i) -
        logEnergy 1 (RelativeBounds.eigenvalues A B i) (u i)))) := by
  let b := relativeOffset B m n
  let q := AffineHermite.gaussianDensity (relativeWhitening A B) b
  let O := rotation A B
  let u := O b
  let θ := variances A B
  let f := fun x => Real.sqrt (q x / standardDensity x)
  let g := product (fun i => GaussianHermite.rootRatio (u i) (θ i))
  have hθ (i : ι) : θ i ≠ 0 := variances_ne_zero A B i
  have hf : MemLp f 2 (standardDensity (ι := ι)).toMeasure :=
    q.sqrt_ratio_memLp standardDensity standardDensity_pos
  have hg : MemLp g 2 (standardDensity (ι := ι)).toMeasure :=
    product_memLp _ (fun i => GaussianHermite.rootRatio_memLp (u i) (θ i) (hθ i))
  have hfg (x : ι → ℝ) : f x = g (O x) := by
    dsimp only [f,g]
    rw [diagonal_rootRatio_product, standardDensity_invariant O (rotation_preservesSquares A B)]
    have hx : q x = diagonalPDF u θ (O x) := relativeDensity_eq_diagonal A B m n x
    rw [hx]
  exact DegreeSum.weighted_hasSum (coefficient f hf) (coefficient g hg)
    (cumulative_eq O (rotation_preservesSquares A B) f g hf hg hfg) hρ
    (diagonal_weighted_hasSum u θ hθ hρ hdom)

/-- Claim A.1 in spectral form, at the manuscript's exact choice of ρ. -/
theorem claim_A1_spectral (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {K : ℝ} (hK : 1 ≤ K)
    (hlower : ∀ i, (RelativeBounds.eigenvalues A B i)⁻¹ ≤ K)
    (hupper : ∀ i, RelativeBounds.eigenvalues A B i ≤ K) :
    let b := relativeOffset B m n
    let q := AffineHermite.gaussianDensity (relativeWhitening A B) b
    let u := rotation A B b
    HasSum (fun a : ι → ℕ => HermiteParameters.rho K ^ (∑ i, a i) *
      coefficient (fun x => Real.sqrt (q x / standardDensity x))
        (q.sqrt_ratio_memLp standardDensity standardDensity_pos) a ^ 2)
      (Real.exp (HermiteParameters.logWeightedEnergy K (RelativeBounds.eigenvalues A B) u)) := by
  have hρ := (show (0:ℝ) ≤ 1 by norm_num).trans (HermiteParameters.rho_gt_one hK).le
  have hw := weighted_hasSum A B m n hρ (fun i =>
    rho_abs_cayley_lt_one hK (RelativeBounds.eigenvalues_pos A B i) (hlower i) (hupper i))
  dsimp only at hw
  rw [Finset.sum_sub_distrib, sum_normalized_logEnergy _ _ hK
    (RelativeBounds.eigenvalues_pos A B) hlower hupper] at hw
  exact hw

end GMM.RotatedEnergy

end

/-! ## RotatedTilt -/
/-!
# Completing the square and keeping the Gaussian normalization constant

These statements use the original variables on the density and series sides.
The tilted densities on the right are evaluated in the covariance eigenbasis.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace GMM.RotatedTilt
open TensorApproximation TensorHermite GaussianRotation GaussianDiagonalization
open RelativeGaussian GaussianEnergyNormalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def root (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n x : ι → ℝ) :=
  Real.sqrt (AffineHermite.gaussianDensity (relativeWhitening A B) (relativeOffset B m n) x /
    standardDensity x)

def normalizer (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :=
  ∏ i, GaussianHermite.tiltConstant (rotation A B (relativeOffset B m n) i) (variances A B i)

theorem normalizer_pos (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    0 < normalizer A B m n :=
  Finset.prod_pos fun _ _ => GaussianHermite.tiltConstant_pos _ _

/-- Claim A.2 in the eigenbasis of the relative covariance. -/
theorem claim_A2 (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n x : ι → ℝ) :
    let u := rotation A B (relativeOffset B m n)
    let θ := variances A B
    root A B m n x * standardDensity x = normalizer A B m n *
      diagonalPDF (fun i => GaussianHermite.tiltedMean (u i) (θ i))
        (fun i => GaussianHermite.tiltedVariance (θ i)) (rotation A B x) := by
  intro u θ
  unfold root
  rw [relativeDensity_eq_diagonal, ← standardDensity_invariant (rotation A B)
    (rotation_preservesSquares A B) x, ← diagonal_rootRatio_product]
  simp only [product, standardDensity, diagonalPDF, normalizer, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    GaussianHermite.rootRatio_times_phi (u i) (θ i) (variances_ne_zero A B i) _

theorem normalizer_eq_integral (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ) :
    (∫ x, root A B m n x ∂(standardDensity (ι := ι)).toMeasure) = normalizer A B m n := by
  rw [Density.integral_toMeasure]
  simp_rw [mul_comm (standardDensity _) (root A B m n _), claim_A2]
  rw [integral_const_mul, integral_comp_rotation (rotation A B) (rotation_preservesSquares A B),
    diagonalPDF_integral_one _ _
      (fun i => GaussianHermite.tiltedVariance_ne_zero _ (variances_ne_zero A B i)), mul_one]

/-- Claim A.3, with the normalization factor explicitly retained. -/
theorem claim_A3 (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdom : ∀ i, |ρ * cayley (RelativeBounds.eigenvalues A B i)| < 1) :
    let u := rotation A B (relativeOffset B m n)
    let q := AffineHermite.gaussianDensity (relativeWhitening A B) (relativeOffset B m n)
    HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) *
      coefficient (root A B m n) (q.sqrt_ratio_memLp standardDensity standardDensity_pos) a ^ 2)
      (normalizer A B m n ^ 2 *
        Real.exp (∑ i, logEnergy ρ (RelativeBounds.eigenvalues A B i) (u i))) := by
  intro u q
  have hu : normalizer A B m n ^ 2 *
      Real.exp (∑ i, logEnergy 1 (RelativeBounds.eigenvalues A B i) (u i)) = 1 := by
    rw [normalizer, ← Finset.prod_pow, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ =>
      GaussianHermite.tilt_unit_energy (u i) (variances A B i) (variances_ne_zero A B i)
  have hw := RotatedEnergy.weighted_hasSum A B m n hρ hdom
  dsimp only at hw
  rw [Finset.sum_sub_distrib, Real.exp_sub] at hw
  let r (t : ℝ) := Real.exp (∑ i, logEnergy t (RelativeBounds.eigenvalues A B i) (u i))
  have he : normalizer A B m n ^ 2 * r ρ = r ρ / r 1 := by
    apply (eq_div_iff (show r 1 ≠ 0 from Real.exp_ne_zero _)).mpr
    calc
      _ = (normalizer A B m n ^ 2 * r 1) * r ρ := by ring
      _ = r ρ := by rw [show normalizer A B m n ^ 2 * r 1 = 1 from hu, one_mul]
  rw [show normalizer A B m n ^ 2 *
    Real.exp (∑ i, logEnergy ρ (RelativeBounds.eigenvalues A B i) (u i)) = r ρ / r 1 from he]
  exact hw

/-- Claim A.4 evaluated by spectral coordinates. -/
theorem claim_A4_spectral (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    (hupper : ∀ i, RelativeBounds.eigenvalues A B i < 2) :
    let b := relativeOffset B m n
    let q := AffineHermite.gaussianDensity (relativeWhitening A B) b
    let u := rotation A B b
    (∫ x, q x ^ 2 / standardDensity x) =
      Real.exp (∑ i, GaussianEnergy.logSquareFactor (u i) (variances A B i)) := by
  intro b q u
  have he (x : ι → ℝ) : q x ^ 2 / standardDensity x =
      diagonalPDF u (variances A B) (rotation A B x) ^ 2 / standardDensity (rotation A B x) := by
    rw [standardDensity_invariant (rotation A B) (rotation_preservesSquares A B)]
    rw [show q x = diagonalPDF u (variances A B) (rotation A B x) from
      relativeDensity_eq_diagonal A B m n x]
  simp_rw [he]
  rw [integral_comp_rotation (rotation A B) (rotation_preservesSquares A B)
    (fun y => diagonalPDF u (variances A B) y ^ 2 / standardDensity y)]
  exact GaussianEnergy.product_gaussian_square_integral u _ (variances_ne_zero A B) hupper

end GMM.RotatedTilt

end

/-! ## DetEnergy -/
/-!
# Appendix A. The matrix formula for the weighted Hermite energy

The scalar log energies are evaluated in one orthonormal basis for Q.
Every matrix in the determinant and the mean term is diagonal in the
same basis. The convergence condition ensures positivity of both the
determinant factors and the denominators in the quadratic form.
-/

noncomputable section
open Matrix
open scoped BigOperators
namespace GMM.DetEnergy
open GaussianEnergyNormalization Whitening

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def W (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := (Q - 1) * Q⁻¹ * (Q - 1)

/-- The determinant and inverse-matrix expression from Claim A.5. -/
def matrixEnergy (Q : Matrix ι ι ℝ) (ρ : ℝ) (m : ι → ℝ) : ℝ :=
  (Real.sqrt (1 - ((ρ^2 - 1)/4) • W Q).det)⁻¹ *
    Real.exp ((ρ-1)/2 * (m ⬝ᵥ (((2:ℝ) • (1 : Matrix ι ι ℝ) -
      (ρ-1) • (Q - 1))⁻¹).mulVec m))

private def Rep (U X : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  X = U * diagonal x * U.transpose

section
variable {U X Y : Matrix ι ι ℝ} {x y : ι → ℝ}

private theorem rep_one (hv : U * U.transpose = 1) :
    Rep U 1 (fun _ => 1) := by
  unfold Rep
  simp [hv]

private theorem rep_sub (hx : Rep U X x) (hy : Rep U Y y) :
    Rep U (X - Y) (fun i => x i - y i) := by
  unfold Rep at *
  rw [hx, hy, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

private theorem rep_add (hx : Rep U X x) (hy : Rep U Y y) :
    Rep U (X + Y) (fun i => x i + y i) := by
  unfold Rep at *
  rw [hx, hy, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]

private theorem rep_smul (c : ℝ) (hx : Rep U X x) :
    Rep U (c • X) (fun i => c * x i) := by
  unfold Rep at *
  rw [hx, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

private theorem rep_mul (hu : U.transpose * U = 1) (hx : Rep U X x) (hy : Rep U Y y) :
    Rep U (X * Y) (fun i => x i * y i) := by
  unfold Rep at *
  rw [hx, hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U.transpose U,
    hu, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

private theorem rep_inv (hu : U.transpose * U = 1) (hv : U * U.transpose = 1)
    (hx : Rep U X x) (h : ∀ i, 0 < x i) :
    Rep U X⁻¹ (fun i => (x i)⁻¹) := by
  unfold Rep
  apply Matrix.inv_eq_left_inv
  have hi : Rep U (U * diagonal (fun i => (x i)⁻¹) * U.transpose)
      (fun i => (x i)⁻¹) := rfl
  have e := rep_mul hu hi hx
  have he : (fun i => (x i)⁻¹ * x i) = fun _ => (1 : ℝ) := by
    funext i
    exact inv_mul_cancel₀ (h i).ne'
  rw [he] at e
  exact Eq.trans e (Eq.symm (rep_one hv))

private theorem rep_det (hv : U * U.transpose = 1) (hx : Rep U X x) :
    X.det = ∏ i, x i := by
  have h := congrArg Matrix.det hv
  rw [Matrix.det_mul, Matrix.det_one] at h
  unfold Rep at hx
  rw [hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm,
    h, one_mul]

private theorem rep_quad (hx : Rep U X (fun i => (x i)⁻¹)) (m : ι → ℝ) :
    m ⬝ᵥ X.mulVec m = ∑ i, (U.transpose.mulVec m i)^2 / x i := by
  have hm : m ᵥ* U = U.transpose.mulVec m := by
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  unfold Rep at hx
  rw [hx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hm]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, div_eq_mul_inv]
  ring

end

private theorem positive_terms (ρ : ℝ) {t : ℝ} (ht : 0 < t)
    (h : |ρ * cayley t| < 1) :
    0 < 1 - ρ^2 * cayley t ^ 2 ∧ 0 < 2 - (ρ-1)*(t-1) := by
  have hp := sub_pos.mpr (abs_lt.mp h).2
  have hn : 0 < 1 + ρ * cayley t := by linarith only [(abs_lt.mp h).1]
  constructor
  · nlinarith only [mul_pos hp hn]
  · rw [one_sub_mul_cayley ρ ht] at hp
    exact (div_pos_iff_of_pos_right (by positivity)).mp hp

private theorem exp_det {d : ℝ} (hd : 0 < d) :
    Real.exp (-(1/2:ℝ) * Real.log d) = (Real.sqrt d)⁻¹ := by
  rw [← Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hd)), Real.log_inv,
    Real.log_sqrt hd.le]
  congr 1
  ring

set_option maxHeartbeats 900000 in
/-- Claim A.5 in matrix coordinates. The scalar expression on the left is
the normalized Hermite energy in the eigenbasis of Q. -/
theorem formula (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (ρ : ℝ) (m : ι → ℝ)
    (hdom : ∀ i, |ρ * cayley (hQ.isHermitian.eigenvalues i)| < 1) :
    let θ := hQ.isHermitian.eigenvalues
    let u := (basisMatrix Q hQ.isHermitian).transpose.mulVec m
    Real.exp (∑ i, (logEnergy ρ (θ i) (u i) - logEnergy 1 (θ i) (u i))) =
      matrixEnergy Q ρ m := by
  intro θ u
  let U := basisMatrix Q hQ.isHermitian
  have hu : U.transpose * U = 1 := basis_left Q hQ.isHermitian
  have hv : U * U.transpose = 1 := basis_right Q hQ.isHermitian
  have hθ : ∀ i, 0 < θ i := hQ.eigenvalues_pos
  have hq : Rep U Q θ := diagonalization Q hQ.isHermitian
  have h₁ := rep_one hv
  have hr := rep_sub hq h₁
  let e := fun i => 2 - (ρ-1)*(θ i-1)
  let d := fun i => 1 - ((ρ^2-1)/4) * ((θ i-1)^2 / θ i)
  let X := 1 - ((ρ^2-1)/4) • W Q
  let Y := (2:ℝ) • (1 : Matrix ι ι ℝ) - (ρ-1) • (Q - 1)
  have hW : Rep U (W Q) (fun i => (θ i-1)^2 / θ i) := by
    have he : (fun i => (θ i-1) * (θ i)⁻¹ * (θ i-1)) =
        (fun i => (θ i-1)^2 / θ i) := by
      funext i
      rw [div_eq_mul_inv]
      ring
    rw [← he]
    exact rep_mul hu (rep_mul hu hr (rep_inv hu hv hq hθ)) hr
  have hX : Rep U X d := rep_sub h₁ (rep_smul ((ρ^2-1)/4) hW)
  have hY : Rep U Y e := by
    simpa only [mul_one, e] using rep_sub (rep_smul 2 h₁) (rep_smul (ρ-1) hr)
  have hpos (i : ι) := positive_terms ρ (hθ i) (hdom i)
  have hd (i : ι) : 0 < d i := by
    unfold d
    rw [← determinant_normalization ρ (hθ i)]
    exact div_pos (hpos i).1 (one_sub_cayley_sq_pos (hθ i))
  have he (i : ι) : 0 < e i := (hpos i).2
  have hdet : 0 < X.det := by
    rw [rep_det hv hX]
    exact Finset.prod_pos fun i _ => hd i
  have hs : (∑ i, (logEnergy ρ (θ i) (u i) - logEnergy 1 (θ i) (u i))) =
      -(1/2:ℝ) * Real.log X.det + (ρ-1)/2 * (m ⬝ᵥ (Y⁻¹).mulVec m) := by
    rw [rep_det hv hX, Real.log_prod (fun i _ => (hd i).ne'),
      rep_quad (x := e) (rep_inv hu hv hY he) m,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      logEnergy_normalization ρ (u i) (hθ i) (hpos i).1.ne' (he i).ne'
  rw [hs, Real.exp_add, exp_det hdet]
  rfl

set_option maxHeartbeats 800000 in
/-- Matrix form of the Gaussian square integral in Claim A.4. -/
theorem square_formula (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (m : ι → ℝ)
    (hupper : ∀ i, hQ.isHermitian.eigenvalues i < 2) :
    let θ := hQ.isHermitian.eigenvalues
    let u := (basisMatrix Q hQ.isHermitian).transpose.mulVec m
    Real.exp (∑ i, (-(1/2:ℝ) * Real.log (θ i * (2 - θ i)) + (u i)^2 / (2 - θ i))) =
      (Real.sqrt (Q * ((2:ℝ) • (1 : Matrix ι ι ℝ) - Q)).det)⁻¹ *
        Real.exp (m ⬝ᵥ (((2:ℝ) • (1 : Matrix ι ι ℝ) - Q)⁻¹).mulVec m) := by
  intro θ u
  let U := basisMatrix Q hQ.isHermitian
  have hu : U.transpose * U = 1 := basis_left Q hQ.isHermitian
  have hv : U * U.transpose = 1 := basis_right Q hQ.isHermitian
  have hq : Rep U Q θ := diagonalization Q hQ.isHermitian
  let Y := (2:ℝ) • (1 : Matrix ι ι ℝ) - Q
  let e := fun i => 2 - θ i
  have hY : Rep U Y e := by
    simpa only [mul_one, e] using rep_sub (rep_smul 2 (rep_one hv)) hq
  have hX := rep_mul hu hq hY
  have he (i : ι) : 0 < e i := sub_pos.mpr (hupper i)
  have hd (i : ι) : 0 < θ i * e i := mul_pos (hQ.eigenvalues_pos i) (he i)
  have hdet : 0 < (Q * Y).det := by
    rw [rep_det hv hX]
    exact Finset.prod_pos fun i _ => hd i
  have hs : (∑ i, (-(1/2:ℝ) * Real.log (θ i * (2 - θ i)) + (u i)^2 / (2 - θ i))) =
      -(1/2:ℝ) * Real.log (Q * Y).det + (m ⬝ᵥ (Y⁻¹).mulVec m) := by
    rw [rep_det hv hX, Real.log_prod (fun i _ => (hd i).ne'),
      rep_quad (x := e) (rep_inv hu hv hY he) m,
      Finset.mul_sum, Finset.sum_add_distrib]
  rw [hs, Real.exp_add, exp_det hdet]

/-- The covariance and mean parameters of the exponential tilt. -/
def cayleyMatrix (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := (Q - 1) * (Q + 1)⁻¹

def tiltMean (Q : Matrix ι ι ℝ) (m : ι → ℝ) : ι → ℝ :=
  ((Q + 1)⁻¹).mulVec m

def tiltEnergy (Q : Matrix ι ι ℝ) (ρ : ℝ) (m : ι → ℝ) : ℝ :=
  let B := cayleyMatrix Q
  let b := tiltMean Q m
  (Real.sqrt (1 - (ρ^2) • (B^2)).det)⁻¹ *
    Real.exp (ρ * (b ⬝ᵥ ((1 - ρ • B)⁻¹).mulVec b))

set_option maxHeartbeats 900000 in
theorem tilt_formula (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (ρ : ℝ) (m : ι → ℝ)
    (hdom : ∀ i, |ρ * cayley (hQ.isHermitian.eigenvalues i)| < 1) :
    let θ := hQ.isHermitian.eigenvalues
    let u := (basisMatrix Q hQ.isHermitian).transpose.mulVec m
    Real.exp (∑ i, logEnergy ρ (θ i) (u i)) = tiltEnergy Q ρ m := by
  intro θ u
  let U := basisMatrix Q hQ.isHermitian
  have hu : U.transpose * U = 1 := basis_left Q hQ.isHermitian
  have hv : U * U.transpose = 1 := basis_right Q hQ.isHermitian
  have hq : Rep U Q θ := diagonalization Q hQ.isHermitian
  have h₁ := rep_one hv
  have hip := rep_inv hu hv (rep_add hq h₁)
    (fun i => add_pos (hQ.eigenvalues_pos i) zero_lt_one)
  let B := cayleyMatrix Q
  let b := tiltMean Q m
  have hB : Rep U B (fun i => cayley (θ i)) := by
    simpa only [cayley, div_eq_mul_inv, B, cayleyMatrix] using rep_mul hu (rep_sub hq h₁) hip
  have hb : U.transpose.mulVec b = fun i => u i / (θ i + 1) := by
    unfold b tiltMean
    unfold Rep at hip
    rw [hip, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu,
      Matrix.one_mul, ← Matrix.mulVec_mulVec]
    funext i
    rw [Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
  let e := fun i => 1 - ρ * cayley (θ i)
  let d := fun i => 1 - ρ^2 * cayley (θ i)^2
  let X := 1 - (ρ^2) • (B^2)
  let Y := 1 - ρ • B
  have hX : Rep U X d := by
    simpa only [X, d, pow_two] using rep_sub h₁ (rep_smul (ρ*ρ) (rep_mul hu hB hB))
  have hY : Rep U Y e := rep_sub h₁ (rep_smul ρ hB)
  have hd (i : ι) : 0 < d i := (positive_terms ρ (hQ.eigenvalues_pos i) (hdom i)).1
  have he (i : ι) : 0 < e i := sub_pos.mpr (abs_lt.mp (hdom i)).2
  have hdet : 0 < X.det := by
    rw [rep_det hv hX]
    exact Finset.prod_pos fun i _ => hd i
  have hs : (∑ i, logEnergy ρ (θ i) (u i)) =
      -(1/2:ℝ) * Real.log X.det + ρ * (b ⬝ᵥ (Y⁻¹).mulVec b) := by
    rw [rep_det hv hX, Real.log_prod (fun i _ => (hd i).ne'),
      rep_quad (x := e) (rep_inv hu hv hY he) b, hb]
    simp only [logEnergy, d, e, Finset.sum_add_distrib, Finset.mul_sum, mul_div_assoc]
  rw [hs, Real.exp_add, exp_det hdet]
  rfl

open TensorApproximation TensorHermite GaussianDiagonalization GaussianRotation RelativeGaussian

/-- Claim A.3, with the original Hermite coefficients, normalization
constant, determinant and inverse quadratic form from Equation (13). -/
theorem claim_A3 (A D : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdom : ∀ i, |ρ * cayley (RelativeBounds.eigenvalues A D i)| < 1) :
    let Q := relativeCovariance (relativeMatrix A D)
    let μ := relativeOffset D m n
    let q := AffineHermite.gaussianDensity (relativeWhitening A D) μ
    HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) *
      coefficient (RotatedTilt.root A D m n)
        (q.sqrt_ratio_memLp standardDensity standardDensity_pos) a ^ 2)
      (RotatedTilt.normalizer A D m n ^ 2 * tiltEnergy Q ρ μ) := by
  have hw := RotatedTilt.claim_A3 A D m n hρ hdom
  have he := tilt_formula _ (RelativeBounds.relativeCovariance_posDef A D) ρ
    (relativeOffset D m n) hdom
  have hr (b : ι → ℝ) : rotation A D b =
      (basisMatrix (relativeCovariance (relativeMatrix A D))
        (RelativeBounds.relativeCovariance_posDef A D).isHermitian).transpose.mulVec b := by
    let U := (RelativeBounds.relativeCovariance_posDef A D).isHermitian.eigenvectorUnitary
    change (↑(star U) : Matrix ι ι ℝ).mulVec b = (U : Matrix ι ι ℝ).transpose.mulVec b
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  dsimp only at hw he ⊢
  rw [hr] at hw
  rw [← he]
  exact hw

end GMM.DetEnergy

end

/-! ## MatrixEnergy -/
/-!
# Arbitrary-covariance weighted Hermite identity

The series is indexed by the original Hermite basis in the whitened
coordinates, and its value uses the actual relative covariance and mean.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace GMM.MatrixEnergy
open TensorApproximation TensorHermite GaussianDiagonalization RelativeGaussian
open GaussianEnergyNormalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rotation_eq (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (b : ι → ℝ) :
    rotation A B b =
      (Whitening.basisMatrix (relativeCovariance (relativeMatrix A B))
        (RelativeBounds.relativeCovariance_posDef A B).isHermitian).transpose.mulVec b := by
  let U := (RelativeBounds.relativeCovariance_posDef A B).isHermitian.eigenvectorUnitary
  change (↑(star U) : Matrix ι ι ℝ).mulVec b = (U : Matrix ι ι ℝ).transpose.mulVec b
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Claim A.5, including convergence under the exact spectral domain condition. -/
theorem claim_A5 (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdom : ∀ i, |ρ * cayley (RelativeBounds.eigenvalues A B i)| < 1) :
    let b := relativeOffset B m n
    let q := AffineHermite.gaussianDensity (relativeWhitening A B) b
    HasSum (fun a : ι → ℕ => ρ ^ (∑ i, a i) *
      coefficient (fun x => Real.sqrt (q x / standardDensity x))
        (q.sqrt_ratio_memLp standardDensity standardDensity_pos) a ^ 2)
      (DetEnergy.matrixEnergy (relativeCovariance (relativeMatrix A B)) ρ b) := by
  have hw := RotatedEnergy.weighted_hasSum A B m n hρ hdom
  have he := DetEnergy.formula _ (RelativeBounds.relativeCovariance_posDef A B) ρ
    (relativeOffset B m n) hdom
  dsimp only at hw he ⊢
  rw [rotation_eq A B] at hw
  rw [← he]
  exact hw

/-- Claim A.1 with the paper's choice ρ = 1 + 1/(2K). -/
theorem claim_A1 (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {K : ℝ} (hK : 1 ≤ K)
    (hlower : ∀ i, (RelativeBounds.eigenvalues A B i)⁻¹ ≤ K)
    (hupper : ∀ i, RelativeBounds.eigenvalues A B i ≤ K) :
    let b := relativeOffset B m n
    let q := AffineHermite.gaussianDensity (relativeWhitening A B) b
    HasSum (fun a : ι → ℕ => HermiteParameters.rho K ^ (∑ i, a i) *
      coefficient (fun x => Real.sqrt (q x / standardDensity x))
        (q.sqrt_ratio_memLp standardDensity standardDensity_pos) a ^ 2)
      (DetEnergy.matrixEnergy (relativeCovariance (relativeMatrix A B))
        (HermiteParameters.rho K) b) :=
  claim_A5 A B m n ((show (0:ℝ) ≤ 1 by norm_num).trans (HermiteParameters.rho_gt_one hK).le)
    (fun i => rho_abs_cayley_lt_one hK (RelativeBounds.eigenvalues_pos A B i)
      (hlower i) (hupper i))

/-- Claim A.4, the Gaussian density square integral in original coordinates. -/
theorem claim_A4 (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    (hupper : ∀ i, RelativeBounds.eigenvalues A B i < 2) :
    let Q := relativeCovariance (relativeMatrix A B)
    let b := relativeOffset B m n
    let q := AffineHermite.gaussianDensity (relativeWhitening A B) b
    (∫ x, q x ^ 2 / standardDensity x) =
      (Real.sqrt (Q * ((2:ℝ) • (1 : Matrix ι ι ℝ) - Q)).det)⁻¹ *
        Real.exp (b ⬝ᵥ (((2:ℝ) • (1 : Matrix ι ι ℝ) - Q)⁻¹).mulVec b) := by
  have hw := RotatedTilt.claim_A4_spectral A B m n hupper
  dsimp only at hw ⊢
  rw [rotation_eq A B] at hw
  exact hw.trans (DetEnergy.square_formula _ (RelativeBounds.relativeCovariance_posDef A B)
    (relativeOffset B m n) hupper)

end GMM.MatrixEnergy

end

/-! ## GoodBad -/
/-!
# The two regional estimates in the proof of Lemma A.10

These versions use set integrals and permit vanishing densities. The good
region estimate retains the signed mass correction. On the bad region the
positive log moment enters through Cauchy–Schwarz.
-/

noncomputable section
open MeasureTheory

namespace GMM.Floor

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The complement of the good set on the support of the target. Points
with zero target density make zero contribution to each integral. -/
def badSet (q p : Density μ) : Set X := {x | Real.sqrt (p x / q x) < 1 / 2}

theorem badSet_measurable (q p : Density μ) : NullMeasurableSet (badSet q p) μ :=
  nullMeasurableSet_lt (p.integrable.aemeasurable.div q.integrable.aemeasurable).sqrt
    aemeasurable_const

private theorem region_le {s : Set X} (hs : NullMeasurableSet s μ)
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, (x ∈ s → f x ≤ g x) ∧ (x ∉ s → 0 ≤ g x)) :
    (∫ x in s, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  rw [← integral_indicator₀ hs]
  apply integral_mono_ae (hf.indicator₀ hs) hg
  filter_upwards [h] with x hx
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    exact hx.1 hxs
  · rw [Set.indicator_of_notMem hxs]
    exact hx.2 hxs

private theorem good_correction {q p γ : ℝ} (hq : 0 < q) (hp : 0 ≤ p) :
    q * (4 * γ + 2 * (1 - Real.sqrt (p / q)) + 4 * (1 - Real.sqrt (p / q)) ^ 2) =
      4 * γ * q + (q - p) + 5 * (Real.sqrt q - Real.sqrt p) ^ 2 := by
  have h1 := weighted_root_ratio_sq hp hq
  have h2 := weighted_root_ratio_error hp hq
  nlinarith only [h1, h2]

/-- Claim A.11, the signed estimate on the good region. -/
theorem claim_A11 (q p h b : Density μ) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hdom : ∀ᵐ x ∂μ, 0 < q x → 0 < h x)
    (hlog : Integrable (fun x => q x * (max 0 (Real.log (q x / h x))) ^ 2) μ) :
    (∫ x in (badSet q p)ᶜ, q x * Real.log (q x / smooth γ p h b x) ∂μ) ≤
      4 * γ + 5 * Witness.hellingerSq q p := by
  let R := fun x => 4 * γ * q x + (q x - p x) + 5 * (Real.sqrt (q x) - Real.sqrt (p x)) ^ 2
  have hpq : Integrable (fun x => q x - p x) μ := q.integrable.sub p.integrable
  have hi : Integrable (fun x => 4 * γ * q x + (q x - p x)) μ :=
    (q.integrable.const_mul _).add hpq
  have hR : Integrable R μ := hi.add ((Witness.hellinger_integrable q p).const_mul _)
  have he : (∫ x, R x ∂μ) = 4 * γ + 5 * Witness.hellingerSq q p := by
    unfold R Witness.hellingerSq
    rw [integral_add hi ((Witness.hellinger_integrable q p).const_mul _),
      integral_add (q.integrable.const_mul _) hpq, integral_sub q.integrable p.integrable]
    simp only [integral_const_mul, q.mass_one, p.mass_one, mul_one, sub_self, add_zero]
  rw [← he]
  apply region_le (badSet_measurable q p).compl
    (lemma_A10 q p h b hγ hγ' hdom hlog).1 hR
  filter_upwards [hdom] with x hx
  dsimp only [R]
  rcases (q.nonneg x).eq_or_lt with hz | hq
  · simp only [← hz, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (p.nonneg x), zero_mul,
      mul_zero, zero_add]
    constructor <;> intro <;> linarith [p.nonneg x]
  constructor
  · intro hxg
    have hng : ¬ Real.sqrt (p x / q x) < 1 / 2 := hxg
    have hs := smooth_ratio_bounds hq (p.nonneg x) (hx hq) (b.nonneg x) hγ hγ'
    have hh := neg_log_le_good_bad hγ hγ' hs.1 hs.2
    rw [ite_eq_right hng, add_zero, ← Real.log_inv, inv_div] at hh
    exact (mul_le_mul_of_nonneg_left hh hq.le).trans_eq (good_correction hq (p.nonneg x))
  · intro hxg
    have hu : Real.sqrt (p x / q x) < 1 / 2 := by
      exact Classical.byContradiction hxg
    rw [← good_correction hq (p.nonneg x)]
    have hu' : 0 ≤ 1 - Real.sqrt (p x / q x) := by linarith
    positivity

/-- Claim A.12, the floor estimate on the bad region. -/
theorem claim_A12 (q p h b : Density μ) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hdom : ∀ᵐ x ∂μ, 0 < q x → 0 < h x)
    (hlog : Integrable (fun x => q x * (max 0 (Real.log (q x / h x))) ^ 2) μ) :
    (∫ x in badSet q p, q x * Real.log (q x / smooth γ p h b x) ∂μ) ≤
      4 * Real.log (1 / γ) * Witness.hellingerSq q p +
      2 * Real.sqrt (Witness.hellingerSq q p) *
        Real.sqrt (∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ) := by
  let f := fun x => |Real.sqrt (q x) - Real.sqrt (p x)|
  let g := fun x => Real.sqrt (q x) * max 0 (Real.log (q x / h x))
  let c := Real.log (1 / γ)
  let R := fun x => 4 * c * f x ^ 2 + 2 * (f x * g x)
  have hc : 0 ≤ c := by
    unfold c
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hγ.le (by linarith))
  have hf : MemLp f 2 μ := by
    simpa only [f, Real.norm_eq_abs, Pi.sub_apply] using
      ((Witness.sqrtDensity_memLp q).sub (Witness.sqrtDensity_memLp p)).norm
  have hg : MemLp g 2 μ := by
    have hm : AEStronglyMeasurable g μ :=
      (q.integrable.aemeasurable.sqrt.mul (aemeasurable_const.max
        (q.integrable.aemeasurable.div h.integrable.aemeasurable).log)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).mpr
    simpa only [g, mul_pow, Real.sq_sqrt (q.nonneg _)] using hlog
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hR : Integrable R μ := (hf.integrable_sq.const_mul _).add (hfg.const_mul _)
  have hR0 (x : X) : 0 ≤ R x := by
    have hf0 : 0 ≤ f x := abs_nonneg _
    have hg0 : 0 ≤ g x := mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
    unfold R
    positivity
  have hnormf : ‖hf.toLp f‖ ^ 2 = Witness.hellingerSq q p := by
    rw [SquareRoot.norm_toLp_sq_eq_integral hf]
    simp only [f, sq_abs, Witness.hellingerSq]
  have hnormg : ‖hg.toLp g‖ ^ 2 = ∫ x, q x * (max 0 (Real.log (q x / h x))) ^ 2 ∂μ := by
    rw [SquareRoot.norm_toLp_sq_eq_integral hg]
    simp only [g, mul_pow, Real.sq_sqrt (q.nonneg _)]
  refine le_trans (region_le (badSet_measurable q p)
    (lemma_A10 q p h b hγ hγ' hdom hlog).1 hR ?_) ?_
  · filter_upwards [hdom] with x hx
    refine ⟨fun hbad => ?_, fun _ => hR0 x⟩
    rcases (q.nonneg x).eq_or_lt with hz | hq
    · rw [← hz, zero_mul]
      exact hR0 x
    have hu : Real.sqrt (p x / q x) < 1 / 2 := hbad
    have hs := smooth_ratio_bounds hq (p.nonneg x) (hx hq) (b.nonneg x) hγ hγ'
    have hl := neg_log_le_of_exp_floor hγ hs.2
    rw [← Real.log_inv, inv_div] at hl
    refine (mul_le_mul_of_nonneg_left hl hq.le).trans ?_
    have hm : q x ≤ 4 * f x ^ 2 := by
      have hu' : 1 ≤ 4 * (1 - Real.sqrt (p x / q x)) ^ 2 := by nlinarith
      unfold f
      rw [sq_abs, ← weighted_root_ratio_error (p.nonneg x) hq]
      nlinarith only [mul_le_mul_of_nonneg_left hu' hq.le]
    have hsqrt : Real.sqrt (q x) ≤ 2 * f x :=
      Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (abs_nonneg _), by nlinarith⟩
    have hmul := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg (q x))
    rw [← sq, Real.sq_sqrt hq.le] at hmul
    have hv := mul_le_mul_of_nonneg_right hmul (le_max_left 0 (Real.log (q x / h x)))
    change q x * (c + max 0 (Real.log (q x / h x))) ≤ R x
    unfold R g
    nlinarith only [hv, mul_le_mul_of_nonneg_left hm hc]
  · unfold R
    rw [integral_add (hf.integrable_sq.const_mul _) (hfg.const_mul _), integral_const_mul,
      integral_const_mul, ← SquareRoot.norm_toLp_sq_eq_integral hf, ← hnormf, ← hnormg,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    dsimp only [c]
    linarith only [integral_mul_le_l2 hf hg]

end GMM.Floor

end

/-! ## CoordinateCost -/
/-!
# Recurrence costs of the scalar rejection sampler

For degree n a trial is charged n+1 recurrence steps. All trials through
acceptance contribute to the cost, using the same Gaussian and uniform
stream as the scalar sample itself.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace GMM.Wald
open FirstAccepted RejectionProcess UniformTrial

theorem total_measurable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : ℕ → Ω → D) (A : Set D) (c : D → ℝ≥0∞) (hm : ∀ i, Measurable (Y i))
    (ha : MeasurableSet A) (hc : Measurable c) : Measurable (total Y A c) := by
  let N := firstSuccessIndex (success Y A)
  let F := fun n : ℕ => fun ω => ∑ k ∈ Finset.range n, c (Y k ω)
  have hn : Measurable N := firstSuccessIndex_measurable _ fun i => hm i ha
  have hf (n : ℕ) : Measurable (F n) := by
    induction n with
    | zero =>
      simp only [F, Finset.range_zero, Finset.sum_empty]
      exact measurable_const
    | succ n ih =>
      simp only [F, Finset.sum_range_succ]
      exact ih.add (hc.comp (hm n))
  intro S hS
  have he : total Y A c ⁻¹' S = ⋃ n, (N ⁻¹' {n}) ∩ (F (n+1) ⁻¹' S) := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨N ω, rfl, h⟩
    · intro h
      obtain ⟨n,hn',hf'⟩ := Set.mem_iUnion.mp h
      change N ω = n at hn'
      subst n
      exact hf'
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (hn (measurableSet_singleton n)).inter (hf (n+1) hS)

attribute [local instance] UniformTrial.coin_prob

def coordinateCost (n : ℕ) : (ℕ → ℝ × ℝ) → ℝ≥0∞ :=
  total trial (test (Proposal.coordinate n) (Proposal.wide n) (3*((n:ℝ)+1)))
    (fun _ => ENNReal.ofReal ((n:ℝ)+1))

theorem coordinateCost_measurable (n : ℕ) : Measurable (coordinateCost n) :=
  total_measurable trial _ _ (fun i => measurable_pi_apply i)
    (measurable_test _ _ _) measurable_const

theorem coordinate_cost (n : ℕ) :
    (∫⁻ ω, coordinateCost n ω ∂trials (Proposal.wide n)) =
      ENNReal.ofReal (3*((n:ℝ)+1)*((n:ℝ)+1)) := by
  have hM : 1 ≤ 3*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb (x : ℝ) : 0 < Proposal.wide n x :=
    gaussianPDFReal_pos 0 (2 * (n : ℝ≥0) + 1) x (by positivity)
  have hdom (x : ℝ) : Proposal.coordinate n x ≤ 3*((n:ℝ)+1) * Proposal.wide n x := by
    rw [Proposal.coordinate_eq]
    exact HermiteEnvelope.proposition_B3 n x
  have he := uniform (Proposal.coordinate n) (Proposal.wide n) _ hM hb hdom
    trial (trials_independent (Proposal.wide n)) (fun i => measurable_pi_apply i)
    _ (trial_law (Proposal.wide n)) id (MeasurePreserving.id _)
    (fun _ => ENNReal.ofReal ((n:ℝ)+1)) measurable_const
  rw [lintegral_const, measure_univ, mul_one,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*((n:ℝ)+1))] at he
  exact he

end GMM.Wald

end

/-! ## ConditionalCost -/
/-!
# Expected work after choosing a block

A trial may include every auxiliary random draw used to compute its proposal.
Only the final proposal and the acceptance coin are used in the test.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace GMM.BlockSampler
open UniformTrial

variable {X J N Ω D : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace D]
    [Fintype J] [Fintype N] [DecidableEq N] [Nonempty N] [Nonempty J] {μ : Measure X}
    (R : OrthonormalReferences μ J N) (A : Feasible J N) (γ : ℝ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)

theorem conditional_cost (href : ∀ j x, 0 < R.reference j x) (j : J)
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → D)
    (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (ν : Measure D) (hlaw : ∀ i, P.map (Y i) = ν)
    (V : D → X × ℝ) (hv : MeasurePreserving V ν ((proposal R j).toMeasure.prod coin))
    (c : D → ℝ≥0∞) (hc : Measurable c) :
    (∫⁻ ω, Wald.total Y (V ⁻¹' test (target R A γ hγ hγ' j) (proposal R j)
      (Fintype.card N : ℝ)) c ω ∂P) =
        ENNReal.ofReal (Fintype.card N : ℝ) * ∫⁻ z, c z ∂ν := by
  have hN : (1 : ℝ) ≤ Fintype.card N := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card N))
  exact Wald.uniform _ _ _ hN (proposal_pos R href j) (target_le R A γ hγ hγ' j)
    Y hi hm ν hlaw V hv c hc

/-- A common upper bound on the mean cost of one trial implies a bound
on the unconditional work, averaging over the block choice as well. -/
theorem weighted_cost (href : ∀ j x, 0 < R.reference j x)
    (P : J → Measure Ω) [∀ j, IsProbabilityMeasure (P j)] (Y : J → ℕ → Ω → D)
    (hi : ∀ j, iIndepFun (Y j) (P j)) (hm : ∀ j i, Measurable (Y j i))
    (ν : J → Measure D) (hlaw : ∀ j i, (P j).map (Y j i) = ν j)
    (V : J → D → X × ℝ)
    (hv : ∀ j, MeasurePreserving (V j) (ν j) ((proposal R j).toMeasure.prod coin))
    (c : J → D → ℝ≥0∞) (hc : ∀ j, Measurable (c j))
    (K : ℝ≥0∞) (hK : ∀ j, (∫⁻ z, c j z ∂ν j) ≤ K) :
    (∑ j, ENNReal.ofReal (weight A γ j) *
      ∫⁻ ω, Wald.total (Y j) (V j ⁻¹' test (target R A γ hγ hγ' j) (proposal R j)
        (Fintype.card N : ℝ)) (c j) ω ∂P j) ≤ ENNReal.ofReal (Fintype.card N : ℝ) * K := by
  calc
    _ ≤ ∑ j, ENNReal.ofReal (weight A γ j) * (ENNReal.ofReal (Fintype.card N : ℝ) * K) := by
      apply Finset.sum_le_sum
      intro j _
      rw [conditional_cost R A γ hγ hγ' href j (Y j) (hi j) (hm j)
        (ν j) (hlaw j) (V j) (hv j) (c j) (hc j)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hK j) zero_le) zero_le
    _ = _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun j _ => (weight_pos A hγ hγ' j).le), weight_sum, ENNReal.ofReal_one, one_mul]

/-- The reference density cancels. Computing the acceptance threshold
requires only the selected block, its weight and its feature vector. -/
theorem acceptance_formula (href : ∀ j x, 0 < R.reference j x) (j : J) (x : X) :
    Rejection.acceptance (target R A γ hγ hγ' j) (proposal R j) (Fintype.card N : ℝ) x =
      ((1 - 2 * γ) * PSD.quadratic (A.block j) (R.feature j x) +
        γ * (A.block j).trace +
        γ / ((Fintype.card J : ℝ) * (Fintype.card N : ℝ)) * (∑ a, R.feature j x a ^ 2)) /
        (weight A γ j * ∑ a, R.feature j x a ^ 2) := by
  have hs := zero_lt_one.trans_le (R.one_le_feature_sq_sum j x)
  have hd := mul_pos (href j x) hs
  have hw := mul_pos (weight_pos A hγ hγ' j) hs
  rw [Rejection.acceptance, proposal_scaled, div_eq_div_iff hd.ne' hw.ne',
    ← mul_assoc, mul_comm _ (weight A γ j), target_scaled, summand,
    PSD.component, proposal_formula]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end GMM.BlockSampler

end

/-! ## DirectApproximation -/
/-! # The pointwise-in-degree guarantees of Lemmas C.3 and 3.1 -/
noncomputable section
namespace GMM.Paper
open AffineHermite RelativeBounds RelativeGaussian WellConditioned MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)

def approximationError (D : ℕ) (c : TensorHermite.Index ι D → ℝ) :=
  ∫ x, gaussianDensity B n x *
    ((∑ a, c a * TensorHermite.tensor (TensorHermite.degrees a) (B (x - n))) -
      Real.sqrt (gaussianDensity A m x / gaussianDensity B n x)) ^ 2

theorem lemma_C3 (K : ℝ) (hK : 1 ≤ K)
    (hs : InBand (relativeCovariance (relativeMatrix A B)) K⁻¹ K) (D : ℕ) :
    ∃ c, approximationError A B m n D c ≤ Real.exp
      (5/16 * covarianceErrorSq A B + displacementSq B m n / (6*K) - ((D:ℝ)+1)/(3*K)) := by
  have hk : 0 < K := by linarith
  have h := eigen_bounds _ (relativeCovariance_posDef A B) _ _ hs
  have hl (i : ι) : (eigenvalues A B i)⁻¹ ≤ K := by
    have hi := one_div_le_one_div_of_le (inv_pos.mpr hk) (h i).1
    simpa only [one_div, inv_inv, eigenvalues] using hi
  let e := 5/16 * covarianceErrorSq A B + displacementSq B m n / (6*K) - ((D:ℝ)+1)/(3*K)
  have hb : 15/16 * K * covarianceErrorSq A B + displacementSq B m n / 2 +
      6 * K * Real.log (1 / Real.exp (e/2)) ≤ (D:ℝ)+1 := by
    rw [one_div,Real.log_inv,Real.log_exp]
    unfold e
    apply le_of_eq
    field_simp
    ring
  obtain ⟨c,hc⟩ := GaussianApproximation.exists_coefficients A B m n K hK hl
    (fun i => (h i).2) _ (Real.exp_pos _) D hb
  refine ⟨c, hc.trans_eq ?_⟩
  rw [sq, ← Real.exp_add, add_halves]

theorem lemma_3_1 {α β vQ vμ : ℝ} (hα : 0 < α) (hβ : α ≤ β)
    (hA : InBand (covariance A) α β) (hB : InBand (covariance B) α β)
    (hQ : frobSq (covariance A - covariance B) ≤ vQ ^ 2)
    (hμ : (∑ i, (m i - n i) ^ 2) ≤ vμ ^ 2) (D : ℕ) :
    ∃ c, approximationError A B m n D c ≤ Real.exp
      (5/16 * (vQ / α)^2 + vμ^2 / (6*β) - α*((D:ℝ)+1)/(3*β)) := by
  have hb : 0 < β := hα.trans_le hβ
  have hk : 1 ≤ β/α := (le_div_iff₀ hα).mpr (by simpa using hβ)
  have hs := relative_band A B hα hβ hA hB
  rw [show α/β = (β/α)⁻¹ from (inv_div β α).symm] at hs
  obtain ⟨c,hc⟩ := lemma_C3 A B m n _ hk hs D
  refine ⟨c, hc.trans (Real.exp_le_exp.mpr ?_)⟩
  have hF : covarianceErrorSq A B ≤ (vQ/α)^2 := by
    rw [div_pow, le_div_iff₀ (by positivity : 0 < α^2), mul_comm]
    exact (covariance_error_bound A B hα hB).trans hQ
  have hU : α * displacementSq B m n ≤ vμ^2 := by
    simpa only [WellConditioned.whitening, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe,
      Pi.sub_apply, displacementSq, relativeOffset] using
      (whitening_norm_sq B hα hB (m - n)).trans hμ
  rw [show displacementSq B m n / (6*(β/α)) = α * displacementSq B m n / (6*β) by
        field_simp,
      show ((D:ℝ)+1)/(3*(β/α)) = α*((D:ℝ)+1)/(3*β) by field_simp]
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num))
    (div_le_div_of_nonneg_right hU (by positivity))) le_rfl
end GMM.Paper

end

/-! ## SharpRelative -/
/-!
# The sharp relative Gaussian estimate of Lemma C.4

On the interval from 1 to each relative eigenvalue, the reciprocal is
bounded by K. Factoring the derivative of the scalar remainder preserves
the factor one half before passing to the spectral formula for KL.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GMM.SharpRelative
open WellConditioned RelativeGaussian RelativeBounds AffineHermite

theorem scalar {K x : ℝ} (hK : 1 ≤ K) (hx : K⁻¹ ≤ x) :
    x - 1 - Real.log x ≤ K / 2 * (x - 1)^2 := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hi : K⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hk, one_mul]
    exact hK
  let f (t : ℝ) := K / 2 * (t - 1)^2 - (t - 1 - Real.log t)
  have hd (t : ℝ) (ht : K⁻¹ ≤ t) :
      HasDerivAt f ((t - 1) * (K - t⁻¹)) t := by
    have ht0 := (inv_pos.mpr hk).trans_le ht
    have hh := ((((hasDerivAt_id' t).sub_const 1).pow 2).const_mul (K/2)).sub
      (((hasDerivAt_id' t).sub_const 1).sub (Real.hasDerivAt_log ht0.ne'))
    convert hh using 1
    field_simp
    ring
  have hp (t : ℝ) (ht : K⁻¹ ≤ t) : 0 ≤ K - t⁻¹ := by
    have ht0 := (inv_pos.mpr hk).trans_le ht
    rw [sub_nonneg, ← one_div, div_le_iff₀ ht0]
    rw [← one_div, div_le_iff₀ hk] at ht
    rwa [mul_comm]
  have hmin : f 1 ≤ f x := by
    rcases le_total 1 x with h | h
    · have hg : MonotoneOn f (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · exact fun t ht => (hd t (hi.trans ht)).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hd t (hi.trans (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : 1 ≤ t := interior_subset ht
          rw [(hd t (hi.trans ht')).deriv]
          exact mul_nonneg (sub_nonneg.mpr ht') (hp t (hi.trans ht'))
      exact hg (show (1:ℝ) ∈ Set.Ici 1 from le_rfl) h h
    · have hg : AntitoneOn f (Set.Icc K⁻¹ 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc K⁻¹ 1)
        · exact fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
        · exact fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc K⁻¹ 1 := interior_subset ht
          rw [(hd t ht'.1).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht'.2) (hp t ht'.1)
      exact hg ⟨hx,h⟩ ⟨hi,le_rfl⟩ h
  have hz : f 1 = 0 := by simp [f]
  rw [hz] at hmin
  exact sub_nonneg.mp hmin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem kl_le (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (hl : ∀ i, K⁻¹ ≤ eigenvalues A B i) :
    affineKL A B m n ≤ K/4 * covarianceErrorSq A B + (1/2:ℝ) * displacementSq B m n := by
  have hs : (∑ i, (eigenvalues A B i - 1 - Real.log (eigenvalues A B i))) ≤
      K/2 * ∑ i, (eigenvalues A B i - 1)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => scalar hK (hl i)
  rw [affineKL_spectral_formula, covarianceErrorSq_spectral, displacementSq]
  linarith only [hs]

/-- Lemma C.4 for the relative covariance in arbitrary whitening coordinates. -/
theorem lemma_C4 (A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m n : ι → ℝ)
    {K : ℝ} (hK : 1 ≤ K)
    (hs : InBand (relativeCovariance (relativeMatrix A B)) K⁻¹ K) :
    let F := Real.sqrt (covarianceErrorSq A B)
    let U := Real.sqrt (displacementSq B m n)
    let g := gaussianDensity A m
    let q := gaussianDensity B n
    let L := Real.sqrt (∫ x, g x * affineLogRatio A B m n x ^ 2)
    Real.sqrt (∫ x, g x * LogMixture.positiveLog (g x / q x) ^ 2) ≤ L ∧
      L ≤ K/4 * F^2 + (1/2:ℝ) * U^2 + F / Real.sqrt 2 + Real.sqrt K * U := by
  intro F U g q L
  constructor
  · exact Real.sqrt_le_sqrt (integral_mono
      (GaussianCertificates.positiveLog_moment_integrable A B m n)
      (affineLogRatio_sq_integrable A B m n)
      (fun x => mul_le_mul_of_nonneg_left (GaussianCertificates.positiveLog_sq_le_log_sq _)
        (g.nonneg x)))
  have he := eigen_bounds _ (relativeCovariance_posDef A B) _ _ hs
  have hkl := kl_le A B m n hK (fun i => (he i).1)
  have hlin := quadratic_le_of_eigenvalues_le _
    (relativeCovariance_posDef A B).isHermitian K (fun i => (he i).2) (relativeOffset B m n)
  change _ ≤ K * displacementSq B m n at hlin
  have hF : F^2 = covarianceErrorSq A B := Real.sq_sqrt (covarianceErrorSq_nonneg A B)
  have hU : U^2 = displacementSq B m n := Real.sq_sqrt (displacementSq_nonneg B m n)
  have h0 := affineKL_nonneg A B m n
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hk : 0 < K := zero_lt_one.trans_le hK
  have ha : 0 ≤ F / Real.sqrt 2 := by positivity
  have hb : 0 ≤ Real.sqrt K * U := by positivity
  have hsq : affineKL A B m n ^ 2 + (F / Real.sqrt 2)^2 + (Real.sqrt K * U)^2 ≤
      (affineKL A B m n + F / Real.sqrt 2 + Real.sqrt K * U)^2 := by
    nlinarith only [mul_nonneg h0 ha, mul_nonneg (add_nonneg h0 ha) hb]
  calc
    L ≤ affineKL A B m n + F / Real.sqrt 2 + Real.sqrt K * U := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      change (∫ x, gaussianDensity A m x * affineLogRatio A B m n x ^ 2) ≤ _
      rw [affineLogRatio_second_moment_covariance]
      refine le_trans ?_ hsq
      refine add_le_add (add_le_add le_rfl ?_) ?_
      · rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hF]
        change (1/2:ℝ) * covarianceErrorSq A B ≤ covarianceErrorSq A B / 2
        exact le_of_eq (by ring)
      · rw [mul_pow, Real.sq_sqrt hk.le, hU]
        exact hlin
    _ ≤ _ := by
      rw [hF, hU]
      exact add_le_add (add_le_add hkl le_rfl) le_rfl

end GMM.SharpRelative

end

/-! ## Configuration -/
/-! # A concrete plan from the two external decoder guarantees -/
noncomputable section
namespace GMM.WarmStart
open Anchors

variable {ι : Type*} [Fintype ι]

abbrev warmRows (ι : Type*) [Fintype ι] (a : ℝ) :=
  rows (Fintype.card ι) (momentOrder a) a

/-- Instantiate the type argument p of Paper.theorem_1_5. The count, draw
and order equalities required there are all reflexive for this definition. -/
def standardPlan (a α β K : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hβ : α ≤ β) (hK : 0 ≤ K)
    (f : Decoder (warmRows ι a) ι) (g : Decoder (warmRows ι a) (ι × ι))
    (hf : ListGuarantee (outputs f) (momentOrder a) K)
    (hg : ListGuarantee (outputs g) (momentOrder a) K) :
    Plan ι (warmRows ι a) (draws a) (momentOrder a) where
  w := a
  α := α
  β := β
  K := K
  C := 4
  hw := ha
  hw1 := ha1
  hα := hα
  hβ := hβ
  hK := hK
  hC := by norm_num
  order := le_rfl
  count := le_rfl
  anchors := le_rfl
  means := f
  matrices := g
  meanKS := hf
  matrixKS := hg

end GMM.WarmStart

end

/-! ## GeneralList -/
/-!
# Lemma C.1 on observable mixture samples

The latent construction is used only to bound one decoder call. The
probability is transferred to the actual observation law before independent
repetition. Every call uses the same unlabeled decoder, and the output is the
concatenation of its lists. No density fitting stage is involved.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
namespace GMM.IID
open IKReduction MainResults SampleSplit

variable {I ι Seed J : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Seed] [Fintype J] {m : ℕ}

set_option maxHeartbeats 2000000 in
/-- With the decoder contract of Proposition C.2 the list on ordinary
IID mixture samples covers every component simultaneously, with failure
probability at most δ. Its length is the per-call list length times the
explicit number of repetitions. -/
theorem coverage_from_decoder (hm : 0 < m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (u : I → ι → ℝ)
    (wmin Δ δ : ℝ) (hmin : 0 < wmin) (hlower : ∀ i, wmin ≤ w i)
    (hΔ : 1 ≤ Δ) (hδ : 0 < δ)
    (decode : Decoder Seed J ι m) (σ : Measure Seed) [IsProbabilityMeasure σ]
    (hstrong : DecoderAt (Batch I ι m) σ decode (wmin/2) Δ)
    (hB : ∀ j i k, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      LinearMap.toMatrix' (decode z.2 z.1 j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      (decode z.2 z.1 j).2 i))
    (hmass : 2 * Real.log 200 / wmin^2 ≤ m) :
    let p := GaussianLearner.targetDensity w hw hsum A u
    let s := Nat.ceil (Real.log (1 / (wmin * δ)) / Real.log 50)
    let train := iid s ((iid m p.toMeasure).prod σ)
    train.real {z | ¬∀ i, ∃ j : Fin s × J,
      GaussianLearner.Coverage (A i) (build decode z j).1 (u i) (build decode z j).2 Δ} ≤ δ := by
  intro p s train
  let _ : IsProbabilityMeasure (labels w) := labels_probability w hw hsum
  let ρ := latentRow w A u
  let P := (iid m ρ).prod σ
  let B := (iid m p.toMeasure).prod σ
  let R := fun z : (Fin m → ι → ℝ) × Seed => decode z.2 z.1
  let bad (i : I) := {z | ¬∃ j, IK (A i) (u i) Δ (R z j)}
  have hbad (i : I) : MeasurableSet (bad i) :=
    IKMeasurable.miss (A i) (u i) Δ R hB
      (fun j => IKMeasurable.cov_entry (fun z => (R z j).1)
        (IKMeasurable.inverse_entry (fun z => (R z j).1) (hB j))) hn
  let visible := fun z : Batch I ι m × Seed => (observations z.1, z.2)
  have hvis : MeasurePreserving visible P B :=
    (map_rows (visible_row w hw hsum A u) m).prod (MeasurePreserving.id σ)
  have hd : MeasurePreserving Prod.fst P (iid m ρ) := measurePreserving_fst
  have hseed : MeasurePreserving Prod.snd P σ := measurePreserving_snd
  have hr (a : Fin m) : MeasurePreserving (fun z : Batch I ι m × Seed => z.1 a) P ρ :=
    (measurePreserving_eval (fun _ : Fin m => ρ) a).comp hd
  have hsingle (i : I) : B.real (bad i) ≤ 1/50 := by
    have hw1 := Finset.single_le_sum (s := Finset.univ) (f := w)
      (fun j _ => hw j) (Finset.mem_univ i)
    have hle : wmin/2 ≤ 1 := by linarith [hlower i]
    have hsel := LatentMean.selection w hw hsum A u Prod.fst hd i (hlower i)
    have hcall := one_call decode σ Prod.fst Prod.snd i (A i) (u i) hle
      (hstrong.strong P) (coordinates hd) (fun a => (hr a).measurable)
      (fun a => (row_facts w hw hsum A u (hr a) i).2.1) measurable_snd
      (pair (MeasurePreserving.id P)) hseed.map_eq
    refine (hvis.measureReal_preimage (hbad i).nullMeasurableSet).symm.trans_le ?_
    exact ListReduction.one_block hm _ hsel.measurable hsel.labels hmin hsel.mass _ hmass hcall
  let Y := fun t : Fin s => fun z : Fin s → (Fin m → ι → ℝ) × Seed => z t
  let L := fun t z => R (Y t z)
  have hY (t : Fin s) : MeasurePreserving (Y t) train B :=
    measurePreserving_eval (fun _ : Fin s => B) t
  have hs : Real.log (Fintype.card I / δ) / Real.log 50 ≤ s :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (repetitions_le w hsum hmin hlower hδ))
  have hall := ListReduction.amplify (P := train) L (fun i => IK (A i) (u i) Δ)
    (fun i => independent_tests Y (coordinates (MeasurePreserving.id train)) (hbad i))
    (fun i t => ((hY t).measureReal_preimage (hbad i).nullMeasurableSet).trans_le (hsingle i))
    hδ hs
  refine (measureReal_mono ?_).trans hall
  intro z hmiss hgood
  apply hmiss
  intro i
  obtain ⟨j,hj⟩ := hgood i
  exact ⟨j,hj.coverage hΔ⟩

end GMM.IID

end

/-! ## WellList -/
/-!
# Lemma D.1. The well-conditioned reference list on observable samples

The algorithm reads three independent unlabeled batches and uniform anchor
indices on each repetition. Labels occur only in the analysis. Every entry
is spectrally clipped, and all components have matches simultaneously except
on an event of probability at most δ/2. No fitting sample or target accuracy
is used in this stage.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace GMM.WarmStart
open Anchors SampleSplit WellConditioned

variable {Ω ι I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype I] [Nonempty I] {n m h l : ℕ} [NeZero n]

/-- Coverage from the masked population certificates, before fitting. -/
theorem coverage_from_population (r : Settings n m h ι)
    (A : I → White ι) (μ : I → ι → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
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
    (hl : Real.log (Fintype.card I / (δ/2)) / Real.log 50 ≤ l) :
    P.real {ω | ¬∀ i, ∃ j, good r (A i) (μ i) (references r Y ω j)} ≤ δ/2 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ListReduction.amplify (P := P) (fun b ω => block r (Y b ω))
    (fun i => good r (A i) (μ i)) hblocks ?_ (by positivity : 0 < δ/2) hl
  intro i b
  exact one_block r (Y b) (A i) (μ i) (s i b) (t i b) (hband i)
    (cov_radius (A i) (hband i) r.hα r.hβ hr)
    ((hs i b).failure (mul_pos (by norm_num) r.ha) hn)
    ((ht i b).failure r.hc hn)
    (anchor_term r (Y b) (μ i) (s i b) (hsel i b) (hdraw i b) (hunif b) hlen)

end GMM.WarmStart

namespace GMM.WellIID
open SampleSplit WarmStart IID Anchors

variable {ι I : Type*} {n m h l : ℕ} [Fintype ι] [DecidableEq ι]

/-- Clipping holds deterministically, including for padded or inaccurate outputs. -/
theorem build_band (r : Settings n m h ι)
    (z : Fin l → Visible ι n m) (j : Fin l × Slots r) :
    WellConditioned.InBand (WellConditioned.covariance (build r z j).1) r.α r.β := by
  let M := unvec (rawCov r (process (z j.1)) j.2.2)
  exact Whitening.band_ofSymmetric (Whitening.symmetrize M)
    (Whitening.symmetrize_isHermitian M) r.hα r.hβ

variable [Nonempty ι] [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NeZero n] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (A : I → White ι) (μ : I → ι → ℝ)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2400000 in
/-- The failure event in (16) is measured under the actual law of the
unlabeled input to the two ordered decoders and their anchor draws. -/
theorem list_failure (p : Plan ι n m h) (hC : 4 ≤ p.C)
    (hmin : ∀ i, p.w ≤ w i)
    (hband : ∀ i, WellConditioned.InBand (WellConditioned.covariance (A i)) p.α p.β)
    (hf : BorelDecoder p.means) (hg : BorelDecoder p.matrices)
    (δ : ℝ) (hδ : 0 < δ) :
    let q := GaussianLearner.targetDensity w hw hsum A μ
    let r := p.config
    let b := repeats p.w δ
    let train := iid b (trialLaw n m q.toMeasure)
    train.real {z | ¬∀ i, ∃ j, good r (A i) (μ i) (build r z j)} ≤ δ/2 := by
  intro q r b train
  have hreg : Regular r := regular_of_decoders r hf hg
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
  have hxs (t : Fin b) : Measurable (fun z => (Y t z).x) :=
    LatentMean.seen_measurable.comp (hU t).measurable
  have hsm (i : I) (t : Fin b) : Measurable (S i t) :=
    mask_measurable _ (LatentMean.selection w hw hsum A μ (U t) (hU t) i (hmin i)).measurable
  have hfails : P.real {z | ¬∀ i, ∃ j, good r (A i) (μ i) (references r Y z j)} ≤ δ/2 := by
    refine coverage_from_population (P := P) r A μ δ hδ Y S R
      hband p.radius_bound ?_ ?_ ?_ ?_ ?_ p.anchors_bound ?_
      (repeats_enough w hsum p.hw hδ hmin)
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
  have hfail : MeasurableSet {z : Fin b → Visible ι n m |
      ¬∀ i, ∃ j, good r (A i) (μ i) (build r z j)} := by
    have he : {z : Fin b → Visible ι n m | ¬∀ i, ∃ j, good r (A i) (μ i) (build r z j)} =
        (⋂ i, ⋃ j, {z : Fin b → Visible ι n m | good r (A i) (μ i) (build r z j)})ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion]
    rw [he]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
      WarmMeasurable.single r (A i) (μ i) (fun z => build r z j)
        (fun u v => (hreg.matrix j.2 u v).comp (measurable_pi_apply j.1))
        (fun u => (hreg.mean j.2 u).comp (measurable_pi_apply j.1))).compl
  exact ((map_rows hrev b).measureReal_preimage hfail.nullMeasurableSet).symm.trans_le hfails

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- Lemma D.1 with explicit constants for list size, samples and work.
Here T is the operation count per block under the indicated KS cost bound.
The errors in (16) are squared Euclidean and squared Frobenius errors. -/
theorem lemma_D1 (p : Plan ι n m h) (hC : 4 ≤ p.C)
    (hmin : ∀ i, p.w ≤ w i)
    (hband : ∀ i, WellConditioned.InBand (WellConditioned.covariance (A i)) p.α p.β)
    (hf : BorelDecoder p.means) (hg : BorelDecoder p.matrices)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : n = rows (Fintype.card ι) h p.w) (hm : m = draws p.w)
    (r : ℕ) (T : ℝ)
    (hT : T ≤ ((m:ℝ)+1) * ((n:ℝ)*((Fintype.card ι:ℝ)+1)^2)^(r*h+1)) :
    let q := GaussianLearner.targetDensity w hw hsum A μ
    let b := repeats p.w δ
    let J := Fin b × Slots p.config
    let L := build (l := b) p.config
    let H := errorFactor p.C p.K * (h:ℝ)
    let d := (Fintype.card ι:ℝ) + 1
    (∀ z j, WellConditioned.InBand (WellConditioned.covariance (L z j).1) p.α p.β) ∧
    (iid b (trialLaw n m q.toMeasure)).real {z | ¬∀ i, ∃ j,
      (∑ k, (μ i k - (L z j).2 k)^2) ≤ p.β * H ∧
      WellConditioned.frobSq (WellConditioned.covariance (A i) -
        WellConditioned.covariance (L z j).1) ≤ p.β^2 * H^2} ≤ δ ∧
    (Fintype.card J:ℝ) ≤ 1600000 * (p.w⁻¹)^4 * Real.log (2/p.w) * Real.log (2/δ) ∧
    (b:ℝ) * (3*n) ≤ d^(49*h) * Real.log (2/δ) ∧
    (b:ℝ) * T ≤ d^(102*(r+1)*h^2) * Real.log (2/δ) := by
  intro q b J L H d
  have hd : 1 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  refine ⟨build_band p.config, ?_, p.warm_resources hd hn hm r δ T hδ hδ1 hT⟩
  have he := list_failure w hw hsum A μ p hC hmin hband hf hg δ hδ
  refine le_trans ((measureReal_mono ?_).trans he) (by linarith)
  intro z hz hall
  apply hz
  intro i
  obtain ⟨j,hu,hv⟩ := hall i
  exact ⟨j,hu,hv.2⟩

end GMM.WellIID

end

/-! ## Conclusions -/
/-!
# Public learning theorems

Each result uses one choice of the list length, fitting degree and number
of rows for the statistical, sampling, and arithmetic conclusions. The
time accounting charges the supplied upper budgets for list decoding and
projection. Standard real and random primitives are treated as unit cost.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GMM.Paper
open SampleSplit

variable {I ι J Seed Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [Nonempty J]

/-- The sampler is tied to the same PSD iterate as the learning algorithm.
Its guarantee includes normalization of the block weights, conditional
termination, the output law on every measurable set and the mean trial count. -/
def Sampler (L : Ω → J → Reference ι) (D : ℕ) (ε : ℝ)
    (he : 0 < ε) (he1 : ε ≤ 1) (s : ℕ) : Prop :=
  ∀ z : Ω × (Fin s → ι → ℝ),
    let R := AffineHermite.references J D (fun j => (L z.1 j).1) (fun j => (L z.1 j).2)
    let T := GaussianLearner.iterationCount (J := J) (ι := ι) D ε
    let A := Learner.fittedParameter R ε he he1 z.2 T
    BlockSampler.Guarantee R A (Budget.gamma ε) (Budget.gamma_pos he)
      ((Budget.gamma_le_quarter he.le he1).trans (by norm_num))
      (run L D ε he he1 (fun i : Fin s => fun u : Fin s → ι → ℝ => u i) z)

theorem sampler (L : Ω → J → Reference ι) (D : ℕ) (ε : ℝ)
    (he : 0 < ε) (he1 : ε ≤ 1) (s : ℕ) : Sampler L D ε he he1 s :=
  fun z => BlockSampler.learned D (fun j => (L z.1 j).1) (fun j => (L z.1 j).2)
    ε he he1 z.2 (GaussianLearner.iterationCount (J := J) (ι := ι) D ε)

variable [Nonempty ι] [Fintype I] [Nonempty I] [MeasurableSpace I]
  [MeasurableSingletonClass I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
  (hsum : ∑ i, w i = 1) (A : I → White ι) (μ : I → ι → ℝ)

section Arbitrary
open General IID IKReduction

set_option maxHeartbeats 2400000 in
/-- Theorem 1.3. K bounds the external sample exponent, inverse-weight
exponent and log list length. The seed is independent on every invocation. -/
theorem theorem_1_3 [MeasurableSpace Seed] {m : ℕ} (K : ℕ)
    (hm : m = decoderRows (Fintype.card ι) K) (a Δ ε δ T L : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hlower : ∀ i, a ≤ w i)
    (hΔ : 1 ≤ Δ) (he : 0 < ε) (he1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (decode : Decoder Seed J ι m) (σ : Measure Seed) [IsProbabilityMeasure σ]
    (hdec : DecoderAt (Batch I ι m) σ decode (a/2) Δ)
    (hB : ∀ j i k, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      LinearMap.toMatrix' (decode z.2 z.1 j).1.toLinearMap i k))
    (hn : ∀ j i, Measurable (fun z : (Fin m → ι → ℝ) × Seed =>
      (decode z.2 z.1 j).2 i))
    (hwgt : a⁻¹ ≤ ((Fintype.card ι : ℝ)+1)^K)
    (hj : (Fintype.card J : ℝ) ≤ 2^K)
    (hT : T ≤ (m : ℝ)^K) (hL0 : 0 ≤ L)
    (hL : L ≤ ((Fintype.card ι : ℝ)+1)^decoderExponent K) :
    let p := GaussianLearner.targetDensity w hw hsum A μ
    let d := (Fintype.card ι : ℝ)
    let b := blocks a δ
    let D := GaussianLearner.degree ε Δ
    let E := exponent (decoderExponent K) ε Δ
    let n := GaussianLearner.sampleCount (J := Fin b × J) (ι := ι) D ε (δ/2)
    let R := GaussianLearner.iterationCount (J := Fin b × J) (ι := ι) D ε
    let N := Fintype.card (TensorHermite.Index ι D)
    let train := iid b ((iid m p.toMeasure).prod σ)
    let refs := IID.build (s := b) decode
    (train.prod (iid n p.toMeasure)).real (failureEvent p refs D ε he he1
      (fun i : Fin n => fun z : Fin n → ι → ℝ => z i)) ≤ δ ∧
    Sampler refs D ε he he1 n ∧
    (E : ℝ) ≤ 6 + 2*(((K:ℝ)*2+9)*((K:ℝ)+1)) + 5000*Δ^3 + 12*Δ*Real.log ε⁻¹ ∧
    (b:ℝ)*m + n ≤ (d+1)^(E*33) * (1 + Real.log (2/(δ/2)))^33 ∧
    (b:ℝ)*T + Complexity.work ((b:ℝ)*Fintype.card J) d N n R L ≤
      (d+1)^(E*57) * (1 + Real.log (2/(δ/2)))^57 := by
  subst m
  have hd : 1 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  obtain ⟨hpos,_,hmass⟩ := decoderRows_spec hd ha hwgt
  exact ⟨fit_from_decoder hpos w hw hsum A μ a Δ ε δ ha hlower hΔ he he1 hδ
    decode σ hdec hB hn hmass, sampler _ _ _ _ _ _, exponent_le K hΔ he he1,
    total_from_decoder (ι := ι) (J := J) K a Δ ε δ T L ha ha1 hΔ he he1 hδ hδ1 hd
      hwgt hj hT hL0 hL⟩
end Arbitrary

section Conditioned
open WarmStart WarmStart.Plan WellIID IID

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2800000 in
/-- Theorem 1.5. The configuration records the two calls to Proposition D.2,
the scale band, the weight lower bound and the two numerical constants.
The sample and moment choices are fixed explicitly below. -/
theorem theorem_1_5 {n m h : ℕ} [NeZero n] (p : Plan ι n m h)
    (hh : h = momentOrder p.w) (hn : n = rows (Fintype.card ι) h p.w)
    (hm : m = draws p.w) (hc : p.C = 4)
    (hmin : ∀ i, p.w ≤ w i)
    (hband : ∀ i, WellConditioned.InBand (WellConditioned.covariance (A i)) p.α p.β)
    (hf : BorelDecoder p.means) (hg : BorelDecoder p.matrices)
    (r : ℕ) (ε δ T L : ℝ)
    (he : 0 < ε) (he1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : T ≤ ((m:ℝ)+1) * ((n:ℝ)*((Fintype.card ι:ℝ)+1)^2)^(r*h+1))
    (hL0 : 0 ≤ L) (hL : L ≤ ((Fintype.card ι:ℝ)+1)^workExponent r h) :
    let q := GaussianLearner.targetDensity w hw hsum A μ
    let d := (Fintype.card ι : ℝ)
    let b := repeats p.w δ
    let κ := p.β / p.α
    let D := WellConditioned.degree ε κ p.config.H
    let E := wellExponent r h κ p.K ε
    let J' := Fin b × Slots p.config
    let s := GaussianLearner.sampleCount (J := J') (ι := ι) D ε (δ/2)
    let R := GaussianLearner.iterationCount (J := J') (ι := ι) D ε
    let N := Fintype.card (TensorHermite.Index ι D)
    let train := iid b (trialLaw n m q.toMeasure)
    let refs := WellIID.build (l := b) p.config
    (train.prod (iid s q.toMeasure)).real (failureEvent q refs D ε he he1
      (fun i : Fin s => fun z : Fin s → ι → ℝ => z i)) ≤ δ ∧
    Sampler refs D ε he he1 s ∧
    (E : ℝ) ≤ (190*((r:ℝ)+1) + 87*(errorFactor 4 p.K)^2) * κ^3 *
      (6 * Real.log (2/p.w))^2 + 12*κ*Real.log ε⁻¹ ∧
    (b:ℝ)*(3*n) + s ≤ (d+1)^(E*33) * (1 + Real.log (2/(δ/2)))^33 ∧
    (b:ℝ)*T + Complexity.work (Fintype.card J') d N s R L ≤
      (d+1)^(E*57) * (1 + Real.log (2/(δ/2)))^57 := by
  have hcost := p.total_resources hh hn hm hc r ε δ T L he he1 hδ hδ1 hT hL0 hL
  exact ⟨fit_from_decoders w hw hsum A μ p hc.ge hmin hband hf hg ε δ he he1 hδ,
    sampler _ _ _ _ _ _, p.wellExponent_le r hh he he1, hcost.2.2.2⟩

end Conditioned
end GMM.Paper

end

