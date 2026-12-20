import Six.Basic
import Mathlib.Probability.CDF

/-!
# Conditional quantile transport on the line

A standard Gaussian supplies a probability level strictly between zero and
one. The lower quantile of any target distribution at that level defines
a monotone transport. Its sublevel sets also give joint measurability for
a family of target distributions indexed by a Markov kernel.
-/

noncomputable section
namespace Six.Talagrand

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

local notation "γ" => gaussianReal 0 1

/-- Lower quantile, used only at levels strictly between zero and one. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ := sInf {x | u ≤ cdf μ x}

/-- Increasing rearrangement of the standard Gaussian into the target law. -/
def T (μ : Measure ℝ) (z : ℝ) : ℝ := quantile μ (cdf γ z)

theorem quantile_le_iff (μ : Measure ℝ) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (x : ℝ) :
    quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds h0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds h1)).exists
  have hn : {y | u ≤ cdf μ y}.Nonempty := ⟨b, hb.le⟩
  have bound (z : ℝ) (hz : cdf μ z < u) : z ∈ lowerBounds {y | u ≤ cdf μ y} := by
    intro y hy
    exact le_of_not_gt fun h => hz.not_ge (le_trans hy (monotone_cdf μ h.le))
  constructor
  · intro hx
    by_contra! h
    have hc : ContinuousWithinAt (cdf μ) (Ioi x) x :=
      continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x)
    obtain ⟨y, hy, hy'⟩ := ((hc.eventually (eventually_lt_nhds h)).and
      self_mem_nhdsWithin).exists
    exact (show x < y from hy').not_ge ((le_csInf hn (bound y hy)).trans hx)
  · intro hx
    exact csInf_le ⟨a, bound a ha⟩ hx

theorem strictMono_gaussian_cdf : StrictMono (cdf γ) := by
  intro x y hxy
  have hp : γ (Ioc x y) ≠ 0 := by
    intro he
    have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero he
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hv
    exact hxy.not_ge hv
  have he := (cdf γ).measure_Ioc x y
  rw [measure_cdf] at he
  exact sub_pos.mp (ENNReal.ofReal_pos.mp (he ▸ pos_of_ne_zero hp))

theorem cdf_pos (z : ℝ) : 0 < cdf γ z :=
  (cdf_nonneg γ (z - 1)).trans_lt (strictMono_gaussian_cdf (sub_lt_self _ one_pos))

theorem cdf_lt_one (z : ℝ) : cdf γ z < 1 :=
  (strictMono_gaussian_cdf (lt_add_one z)).trans_le (cdf_le_one γ _)

theorem T_le_iff (μ : Measure ℝ) (z x : ℝ) :
    T μ z ≤ x ↔ cdf γ z ≤ cdf μ x :=
  quantile_le_iff μ (cdf_pos z) (cdf_lt_one z) x

theorem monotone_T (μ : Measure ℝ) : Monotone (T μ) := by
  intro x y hxy
  exact (T_le_iff μ x _).mpr ((monotone_cdf γ hxy).trans ((T_le_iff μ y _).mp le_rfl))

/-- For an atomless target the distribution function reaches the exact
requested level at the lower quantile, even if it has flat intervals. -/
theorem cdf_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    cdf μ (quantile μ u) = u := by
  let q := quantile μ u
  have he := (cdf μ).measure_singleton q
  rw [measure_cdf, measure_singleton] at he
  have hl := sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp he.symm)
  refine le_antisymm (hl.trans ?_) ((quantile_le_iff μ h0 h1 _).mp le_rfl)
  refine le_of_tendsto ((monotone_cdf μ).tendsto_leftLim q) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact le_of_not_gt fun h => (show x < q from hx).not_ge ((quantile_le_iff μ h0 h1 x).mpr h.le)

/-- Conditional quantile transport is jointly measurable in the parameter
and the Gaussian draw. -/
theorem measurable_T {U : Type*} [MeasurableSpace U] (θ : Kernel U ℝ) [IsMarkovKernel θ] :
    Measurable (fun p : U × ℝ => T (θ p.1) p.2) := by
  refine measurable_of_Iic fun x => ?_
  have hm : Measurable (fun p : U × ℝ => cdf (θ p.1) x) := by
    simp_rw [cdf_eq_real, measureReal_def]
    exact ((θ.measurable_coe measurableSet_Iic).comp measurable_fst).ennreal_toReal
  simp only [preimage, mem_Iic, T_le_iff]
  exact measurableSet_le ((monotone_cdf γ).measurable.comp measurable_snd) hm

/-- The probability level supplied by a standard normal draw is uniform.
The endpoint cases matter for target distributions with bounded support. -/
theorem gaussian_level {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    γ {z | cdf γ z ≤ u} = ENNReal.ofReal u := by
  rcases h0.eq_or_lt with he | hp
  · subst u
    have hz : {z | cdf γ z ≤ 0} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, notMem_empty, iff_false]
      exact (cdf_pos z).not_ge
    rw [hz, measure_empty, ENNReal.ofReal_zero]
  rcases h1.eq_or_lt with he | hlt
  · subst u
    have hu : {z | cdf γ z ≤ 1} = univ := eq_univ_of_forall (cdf_le_one γ)
    rw [hu, measure_univ, ENNReal.ofReal_one]
  let : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have he := cdf_quantile γ hp hlt
  have hs : {z | cdf γ z ≤ u} = Iic (quantile γ u) := by
    ext z
    exact (show cdf γ z ≤ u ↔ z ≤ quantile γ u by
      rw [← strictMono_gaussian_cdf.le_iff_le (a := z), he])
  rw [hs, ← ofReal_cdf, he]

/-- Every real probability measure, with or without atoms, is the exact
law of its increasing transport from a standard Gaussian. -/
theorem mp (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (T μ) γ μ := by
  have hm := (monotone_T μ).measurable
  refine ⟨hm, Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [Measure.map_apply hm measurableSet_Iic, ← ofReal_cdf]
  simp only [preimage, mem_Iic, T_le_iff]
  exact gaussian_level (cdf_nonneg μ x) (cdf_le_one μ x)

/-- The infimum definition also yields a measurable function on the
whole line. At level one it can differ from either neighboring value. -/
theorem measurable_quantile (μ : Measure ℝ) : Measurable (quantile μ) := by
  let S := Ioo (0 : ℝ) 1
  refine measurable_of_restrict_of_restrict_compl (s := S) measurableSet_Ioo ?_ ?_
  · refine measurable_of_Iic fun x => ?_
    have he : S.domRestrict (quantile μ) ⁻¹' Iic x =
        (Subtype.val : S → ℝ) ⁻¹' Iic (cdf μ x) := by
      ext u
      exact quantile_le_iff μ u.property.1 u.property.2 x
    rw [he]
    exact measurable_subtype_coe measurableSet_Iic
  · have he : Sᶜ.domRestrict (quantile μ) = fun u : (Sᶜ : Set ℝ) =>
        if u.val ≤ 0 then sInf (univ : Set ℝ)
        else if 1 < u.val then sInf (∅ : Set ℝ) else quantile μ 1 := by
      funext u
      change quantile μ u.val = _
      split
      · next h =>
          have ha : {x | u.val ≤ cdf μ x} = univ :=
            eq_univ_of_forall (fun x => h.trans (cdf_nonneg μ x))
          rw [quantile, ha]
      · next h =>
          split
          · next h' =>
              have ha : {x | u.val ≤ cdf μ x} = ∅ := by
                ext x
                exact iff_false_intro (not_le.mpr ((cdf_le_one μ x).trans_lt h'))
              rw [quantile, ha]
          · next h' =>
              have hu : u.val = 1 :=
                (le_of_not_gt h').antisymm (le_of_not_gt fun hlt =>
                  u.property ⟨lt_of_not_ge h, hlt⟩)
              rw [hu]
    rw [he]
    exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt measurable_const measurable_subtype_coe)
        measurable_const measurable_const)

/-- The lower quantile transports a uniform draw on the open unit
interval to an arbitrary real probability distribution. -/
theorem quantile_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (quantile μ) (volume.restrict (Ioo (0 : ℝ) 1)) μ := by
  have hm := measurable_quantile μ
  refine ⟨hm, Measure.ext_of_Iic _ _ fun x => ?_⟩
  have he : quantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Iic (cdf μ x) ∩ Ioo 0 1 := by
    ext u
    by_cases h : u ∈ Ioo (0 : ℝ) 1
    · simp only [mem_inter_iff, mem_preimage, mem_Iic, h, and_true]
      exact quantile_le_iff μ h.1 h.2 x
    · simp [h]
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
    he, ← Measure.restrict_apply measurableSet_Iic, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (cdf_le_one μ x),
    Real.volume_Ioc, sub_zero, ofReal_cdf]

end Six.Talagrand
