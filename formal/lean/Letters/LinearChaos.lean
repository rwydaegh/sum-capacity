import Letters.MehlerResidual
import Letters.SharedNoise
import Mathlib.Probability.Moments.Variance

/-!
# First-order contraction for correlated Gaussian observations

A centered function kills the constant term of the Mehler kernel. The
remaining pairing is at most linear near zero. Applying the dyadic bound
to the correlation at the squared parameter then gives the sharp constant.
Independent side variables can be averaged out before this comparison.
-/

noncomputable section

namespace Letters.LinearChaos

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v : Ω → F}

private theorem integrable_pair (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪u x, v x⟫) μ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

private theorem inner_eq (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫ = ∫ x, ⟪u x, v x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem pair_sq (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, ⟪u x, v x⟫ ∂μ| ^ 2 ≤
      (∫ x, ‖u x‖ ^ 2 ∂μ) * (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  have h := real_inner_mul_inner_self_le (hu.toLp u) (hv.toLp v)
  rw [inner_eq, inner_eq, inner_eq] at h
  rw [sq_abs]
  simpa only [real_inner_self_eq_norm_sq, sq] using h

private theorem product_pair [IsProbabilityMeasure μ] (hu : MemLp u 2 μ) :
    MemLp (fun p : Ω × Ω => ⟪u p.1, u p.2⟫) 2 (μ.prod μ) := by
  have hm := (hu.comp_fst μ).aestronglyMeasurable.inner (𝕜 := ℝ)
    (hu.comp_snd μ).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine (hu.norm.integrable_sq.mul_prod hu.norm.integrable_sq).mono'
    (hm.norm.pow 2) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

end Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace F] {f h : E → F} {t : ℝ}

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

private def corr (f h : E → F) (t : ℝ) :=
  ∫ p : E × E, ⟪f p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂

private def smooth (h : E → F) (t : ℝ) (x : E) :=
  ∫ z, h (t • x + Real.sqrt (1 - t ^ 2) • z) ∂γ

private theorem smooth_sq (hh : MemLp h 2 γ) (ht : 0 < t) (ht1 : t < 1) :
    MemLp (smooth h t) 2 γ ∧ (∫ x, ‖smooth h t x‖ ^ 2 ∂γ) = corr h h (t ^ 2) := by
  let H := fun p : E × E => ⟪h p.1, h p.2⟫
  let s := Real.sqrt (1 - t ^ 2)
  let A := fun p : E × E × E => (t • p.1 + s • p.2.1, t • p.1 + s • p.2.2)
  let B := fun p : E × E => (p.1, (t ^ 2) • p.1 + Real.sqrt (1 - (t ^ 2) ^ 2) • p.2)
  have hm : Measurable B := by unfold B; fun_prop
  have ha : MeasurePreserving A ((γ).prod γ₂) ((γ₂).map B) := Chaos.recombination ht ht1
  have hi : Integrable H ((γ₂).map B) := by
    have hf : MeasurePreserving Prod.fst ((γ₂).map B) γ := by
      refine ⟨measurable_fst, ?_⟩
      rw [Measure.map_map measurable_fst hm]
      exact measurePreserving_fst.map_eq
    have hs : MeasurePreserving Prod.snd ((γ₂).map B) γ := by
      refine ⟨measurable_snd, ?_⟩
      rw [Measure.map_map measurable_snd hm]
      exact (Chaos.mix_stdGaussian (t := t ^ 2) (by positivity) (by nlinarith)).map_eq
    exact integrable_pair (hh.comp_measurePreserving hf) (hh.comp_measurePreserving hs)
  have hj : Integrable (H ∘ A) ((γ).prod γ₂) := ha.hasLaw.integrable_comp hi
  have hy : MemLp (fun p : E × E => h (t • p.1 + s • p.2)) 2 γ₂ :=
    hh.comp_measurePreserving (Chaos.mix_stdGaussian ht ht1)
  have he : (fun x => ∫ z, (H ∘ A) (x, z) ∂γ₂) =ᵐ[γ] fun x => ‖smooth h t x‖ ^ 2 := by
    filter_upwards [(hy.integrable (by simp)).prod_right_ae] with x hx
    rw [← real_inner_self_eq_norm_sq]
    exact integral_prod_bilin (innerSL ℝ (E := F)) hx hx
  constructor
  · have hm' : AEStronglyMeasurable (smooth h t) γ :=
      hy.aestronglyMeasurable.integral_prod_right'
    exact (memLp_two_iff_integrable_sq_norm hm').mpr (hj.integral_prod_left.congr he)
  · have hq := ha.hasLaw.integral_comp hi.aestronglyMeasurable
    rw [integral_prod _ hj, integral_map hm.aemeasurable hi.aestronglyMeasurable,
      integral_congr_ae he] at hq
    exact hq

private theorem doubling (hf : MemLp f 2 γ) (hh : MemLp h 2 γ)
    (ht : 0 < t) (ht1 : t < 1) :
    |corr f h t| ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂γ) * |corr h h (t ^ 2)| := by
  obtain ⟨hm, he⟩ := smooth_sq hh ht ht1
  have hy : MemLp (fun p : E × E => h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)) 2 γ₂ :=
    hh.comp_measurePreserving (Chaos.mix_stdGaussian ht ht1)
  have hc : corr f h t = ∫ x, ⟪f x, smooth h t x⟫ ∂γ := by
    have hf' : MemLp (fun p : E × E => f p.1) 2 γ₂ := hf.comp_fst γ
    rw [corr, integral_prod _ (integrable_pair hf' hy)]
    apply integral_congr_ae
    filter_upwards [(hy.integrable (by simp)).prod_right_ae] with x hx
    exact integral_inner hx (f x)
  rw [hc, ← he]
  exact (pair_sq hf hm).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
    (integral_nonneg (fun _ => sq_nonneg _)))

omit [BorelSpace E] in
private theorem remainder_bound {u v : E × E → ℝ} (hu : MemLp u 2 γ₂) (hv : MemLp v 2 γ₂)
    {C : ℝ} (hC : 0 ≤ C) (he : (∫ p, u p ^ 2 ∂γ₂) ≤ C * t ^ 4) :
    |∫ p, u p * v p ∂γ₂| ≤ Real.sqrt C * ‖hv.toLp v‖ * t ^ 2 := by
  have hn : ‖hu.toLp u‖ ≤ Real.sqrt C * t ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq, inner_eq, mul_pow, Real.sq_sqrt hC, ← pow_mul]
    simpa only [Real.inner_apply, sq] using he
  have hi : ⟪hu.toLp u, hv.toLp v⟫ = ∫ p, u p * v p ∂γ₂ := by
    rw [inner_eq]
    simp only [Real.inner_apply]
  rw [← hi]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (by ring))

/-- The diagonal pairing of a centered function is at most linear at zero.
Only the constant term vanishes. The linear coefficient may be nonzero. -/
private theorem small (hh : MemLp h 2 γ) (h0 : (∫ x, h x ∂γ) = 0) :
    ∃ B : ℝ, ∀ᶠ u : ℝ in 𝓝[>] 0, |corr h h u| ≤ B * u := by
  obtain ⟨C, hC, herror⟩ := Mehler.mehler_error E
  let V := fun p : E × E => ⟪h p.1, h p.2⟫
  let L := fun p : E × E => ⟪p.1, p.2⟫ * V p
  have hv : MemLp V 2 γ₂ := product_pair hh
  have hl : Integrable L γ₂ :=
    (product_pair (IsGaussian.memLp_two_id (μ := γ))).integrable_mul hv
  have hz : (∫ p, V p ∂γ₂) = 0 := by
    have hi := hh.integrable (by simp)
    exact (integral_prod_bilin (innerSL ℝ (E := F)) hi hi).trans
      (by rw [h0]; exact inner_zero_right _)
  let c := Real.sqrt C * ‖hv.toLp V‖
  refine ⟨c + |∫ p, L p ∂γ₂|, ?_⟩
  filter_upwards [herror, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with u hu hu0 hu1
  have hu' : 0 < u := hu0
  let R := fun p : E × E => Mehler.K u p.1 p.2 - 1 - u * ⟪p.1, p.2⟫
  have hc : Continuous R :=
    ((Mehler.continuous_K u).sub continuous_const).sub (by fun_prop)
  have hr : MemLp R 2 γ₂ := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hu.1
  have hi : Integrable (fun p => R p * V p) γ₂ := hr.integrable_mul hv
  have he : corr h h u = (∫ p, R p * V p ∂γ₂) + u * ∫ p, L p ∂γ₂ := by
    refine (Mehler.integral_eq_ae hu' hu1 hv.aestronglyMeasurable).trans ?_
    calc
      _ = ∫ p, (R p * V p + u * L p) + V p ∂γ₂ := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => by unfold R L; ring
      _ = _ := by
        rw [integral_add (hi.fun_add (hl.const_mul u)) (hv.integrable (by simp)),
          integral_add hi (hl.const_mul u), integral_const_mul, hz, add_zero]
  rw [he, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (remainder_bound hr hv hC hu.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one hu'.le (le_of_lt hu1) (by decide))
        (by positivity))
  · rw [abs_mul, abs_of_pos hu', mul_comm]

/-- Sharp first-order contraction. Centering is required only on the second
side. The target may be any complete real inner product space. -/
theorem vector_contraction (hf : MemLp f 2 γ) (hh : MemLp h 2 γ)
    (h0 : (∫ x, h x ∂γ) = 0) (ht : 0 < t) (ht1 : t < 1) :
    |∫ p : E × E, ⟪f p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂| ≤
      t * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂γ) * Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂γ) := by
  obtain ⟨B, hb⟩ := small hh h0
  have hf0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂γ := integral_nonneg (fun _ => sq_nonneg _)
  have hh0 : 0 ≤ ∫ x, ‖h x‖ ^ 2 ∂γ := integral_nonneg (fun _ => sq_nonneg _)
  have hz : Tendsto (fun u : ℝ => u ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sq_pos_of_pos (show 0 < u from hu)
  have hd := Chaos.dyadic (A := fun u => |corr h h (u ^ 2)|) hh0
    (fun u hu hu1 => doubling hh hh (by positivity) (by nlinarith)) (hz.eventually hb) ht ht1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hf0, Real.sq_sqrt hh0]
  exact (doubling hf hh ht ht1).trans
    ((mul_le_mul_of_nonneg_left hd hf0).trans_eq (by ring))

section Sides

variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {μ : Measure I} {ν : Measure J} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : I × E → F} {ψ : J × E → F}

private def average (μ : Measure I) (φ : I × E → F) (z : E) := ∫ i, φ (i,z) ∂μ

omit [BorelSpace E] [CompleteSpace F] in
/-- Average over one independent side variable while retaining the Gaussian
noise. This does not increase the second moment. -/
private theorem average_bound (hf : MemLp φ 2 (μ.prod γ)) :
    MemLp (average μ φ) 2 γ ∧
      (∫ z, ‖average μ φ z‖ ^ 2 ∂γ) ≤ ∫ p, ‖φ p‖ ^ 2 ∂μ.prod γ := by
  have hm : AEStronglyMeasurable (average μ φ) γ :=
    hf.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hi : Integrable (fun p => ‖φ p‖ ^ 2) (μ.prod γ) := hf.norm.integrable_sq
  have he : ∀ᵐ z ∂γ, ‖average μ φ z‖ ^ 2 ≤ ∫ i, ‖φ (i,z)‖ ^ 2 ∂μ := by
    filter_upwards [hi.prod_left_ae, (hf.integrable (by simp)).prod_left_ae] with z hz hz'
    let X := fun i => ‖φ (i,z)‖
    have hx : MemLp X 2 μ :=
      (memLp_two_iff_integrable_sq hz'.norm.aestronglyMeasurable).mpr hz
    have hv := variance_nonneg X μ
    rw [variance_eq_sub hx] at hv
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (sub_nonneg.mp hv)
  have hj : Integrable (fun z => ‖average μ φ z‖ ^ 2) γ :=
    hi.integral_prod_right.mono' (hm.norm.pow 2) (he.mono fun z hz => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hz)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hj, ?_⟩
  rw [integral_prod_symm _ hi]
  exact integral_mono_ae hj hi.integral_prod_right he

/-- The extra random inputs need only be independent of each other and
the two standard noises. The second function is centered under its joint
law, with no centering assumption at a fixed value of the side variable. -/
theorem side_contraction (hf : MemLp φ 2 (μ.prod γ)) (hh : MemLp ψ 2 (ν.prod γ))
    (h0 : (∫ p, ψ p ∂ν.prod γ) = 0) (ht : 0 < t) (ht1 : t < 1) :
    |∫ p, ⟪φ (p.1.1, p.2.1), ψ (p.1.2, t • p.2.1 + Real.sqrt (1 - t ^ 2) • p.2.2)⟫
      ∂(μ.prod ν).prod γ₂| ≤
      t * Real.sqrt (∫ p, ‖φ p‖ ^ 2 ∂μ.prod γ) * Real.sqrt (∫ p, ‖ψ p‖ ^ 2 ∂ν.prod γ) := by
  let ξ := (μ.prod ν).prod γ₂
  let Y := fun p : E × E => t • p.1 + Real.sqrt (1 - t ^ 2) • p.2
  have ha : MeasurePreserving (fun p => (p.1.1, p.2.1)) ξ (μ.prod γ) :=
    measurePreserving_fst.prod measurePreserving_fst
  have hy : MeasurePreserving Y γ₂ γ := Chaos.mix_stdGaussian ht ht1
  have hb : MeasurePreserving (fun p => (p.1.2, Y p.2)) ξ (ν.prod γ) :=
    measurePreserving_snd.prod hy
  have hi : Integrable (fun p => ⟪φ (p.1.1, p.2.1), ψ (p.1.2, Y p.2)⟫) ξ :=
    integrable_pair (hf.comp_measurePreserving ha) (hh.comp_measurePreserving hb)
  have he : (∫ p, ⟪φ (p.1.1, p.2.1), ψ (p.1.2, Y p.2)⟫ ∂ξ) =
      corr (average μ φ) (average ν ψ) t := by
    refine (integral_prod_symm _ hi).trans ?_
    apply integral_congr_ae
    have hx : MeasurePreserving Prod.fst γ₂ γ := measurePreserving_fst
    filter_upwards [hx.quasiMeasurePreserving.ae (hf.integrable (by simp)).prod_left_ae,
      hy.quasiMeasurePreserving.ae (hh.integrable (by simp)).prod_left_ae] with p hp hq
    exact integral_prod_bilin (innerSL ℝ (E := F)) hp hq
  obtain ⟨hm, hf'⟩ := average_bound hf
  obtain ⟨hn, hh'⟩ := average_bound hh
  have hz : (∫ z, average ν ψ z ∂γ) = 0 :=
    (integral_prod_symm _ (hh.integrable (by simp))).symm.trans h0
  refine (congrArg abs he).le.trans ((vector_contraction hm hn hz ht ht1).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf') ht.le)
    (Real.sqrt_le_sqrt hh') (Real.sqrt_nonneg _) (by positivity)

end Sides

open Channel

/-- First-order contraction on the shared-noise sampling space of the
two senders. The functions may use both the private input and the label. -/
theorem sender_contraction {n : ℕ} (u v : Sender n) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {f : (u.W × u.I) × Space n → Space n} {h : (v.W × v.I) × Space n → Space n}
    (hf : MemLp f 2 u.law) (hh : MemLp h 2 v.law) (h0 : (∫ p, h p ∂v.law) = 0) :
    |∫ w, ⟪f (w.1.1, w.2.1), h (w.1.2, SharedNoise.correlated t w.2)⟫ ∂SharedNoise.law u v| ≤
      t * Real.sqrt (∫ p, ‖f p‖ ^ 2 ∂u.law) * Real.sqrt (∫ p, ‖h p‖ ^ 2 ∂v.law) :=
  side_contraction (μ := u.joint.dist) (ν := v.joint.dist) hf hh h0 ht ht'

end Letters.LinearChaos
