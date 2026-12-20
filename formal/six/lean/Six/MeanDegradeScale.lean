import Six.PilotCharge

/-! Undo a coordinatewise change of units on a Gaussian observation.
The same diagonal transformation is used for the class means in the
information bound and in the side information of the low divergence. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real FineInformation FineBlock HeatBlocks
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {κ α : Type} [Fintype κ] [MeasurableSpace α]
    (e : OrthonormalBasis κ ℝ (Space n)) (r : κ → ℝ)

def units (hr : ∀ i, 0 < r i) : Space n ≃ᵐ Space n :=
  ⟨⟨rootMap e r, inverseRoot e r, inv_rootMap e r hr, rootMap_inv e r hr⟩,
    (rootMap e r).continuous.measurable, (inverseRoot e r).continuous.measurable⟩

theorem unscale_noise (hr : ∀ i, 0 < r i) (t : ℝ) :
    MeasurePreserving (rootMap e r) (normal n t)
      (HeatBlocks.gaussian e (fun i => t * r i)) := by
  refine ⟨(rootMap e r).continuous.measurable, ?_⟩
  rw [normal, Measure.map_map (rootMap e r).continuous.measurable
    (show Measurable (fun x : Space n => √t • x) by fun_prop), HeatBlocks.gaussian]
  congr 1
  funext x
  apply e.repr.injective
  ext i
  simp only [Function.comp_apply, OrthonormalBasis.repr_apply_apply, rootMap,
    FineRotation.diag_inner, real_inner_smul_right, sqrt_mul' t (hr i).le]
  ring

theorem unscale_info (hr : ∀ i, 0 < r i) (μ : Measure α) [IsProbabilityMeasure μ]
    {m : α → Space n} (hm : Measurable m) (t : ℝ) :
    ListIndex.info (added μ (inverseRoot e r ∘ m) id t) μ =
      ListIndex.info (block e μ m id (fun i => t * r i)) μ := by
  let d := units e r hr
  let J := added μ (inverseRoot e r ∘ m) id t
  let f : Space n × α ≃ᵐ Space n × α :=
    MeasurableEquiv.prodCongr d (MeasurableEquiv.refl _)
  have hj : IsFiniteMeasure J := by unfold J added; infer_instance
  have he : (J.map (Prod.map d id)).fst = J.fst.map d := by
    rw [Measure.fst, Measure.map_map measurable_fst (d.measurable.prodMap measurable_id),
      Measure.fst, Measure.map_map d.measurable measurable_fst]
    rfl
  have hp := Measure.map_prod_map J.fst μ d.measurable measurable_id
  rw [Measure.map_id] at hp
  have hi : ListIndex.info J μ = ListIndex.info (J.map (Prod.map d id)) μ := by
    rw [ListIndex.info, ListIndex.info, he, hp]
    exact Channel.kl_rearrange J (J.fst.prod μ) f
  refine hi.trans ?_
  have h := (MeasurePreserving.id μ).prod (unscale_noise e r hr t)
  have h₁ : Measurable (fun z : α × Space n => (m z.1 + z.2,id z.1)) :=
    ((hm.comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have h₂ : Measurable (fun z : α × Space n => ((inverseRoot e r ∘ m) z.1 + z.2,id z.1)) :=
    ((((inverseRoot e r).continuous.measurable.comp hm).comp measurable_fst).add
      measurable_snd).prodMk measurable_fst
  unfold J
  rw [added, Measure.map_map (d.measurable.prodMap measurable_id) h₂, block,
    ← h.map_eq, Measure.map_map h₁ h.measurable]
  congr 2
  funext z
  refine Prod.ext ?_ rfl
  change rootMap e r (inverseRoot e r (m z.1) + z.2) = m z.1 + rootMap e r z.2
  rw [map_add, rootMap_inv e r hr]

variable [StandardBorelSpace α] [Nonempty α]

/-- A uniform bound over all conditional laws of a bounded mean. -/
theorem info_bounded (μ : Measure α) [IsProbabilityMeasure μ]
    {m : α → Space n} (hm : Measurable m) {C t : ℝ} (hb : ∀ z, ‖m z‖ ≤ C)
    (ht : 0 < t) :
    ListIndex.info (added μ m id t) μ ≤ ENNReal.ofReal (C^2 / (2*t)) := by
  let O : α → Space n := fun _ => 0
  have ho : Measurable O := measurable_const
  have he : joint μ O id = (μ.map O).prod (μ.map id) :=
    (indepFun_const_left (0 : Space n) id).map_prod_eq_prod_map_map
      ho.aemeasurable measurable_id.aemeasurable
  have hz : ListIndex.info (joint μ O id) (μ.map id) = 0 := by
    have hr : (joint μ O id).fst = μ.map O := Measure.fst_map_prodMk ho measurable_id
    rw [ListIndex.info, hr, he, klDiv_self]
  have hc (z : α) : ‖m z - O z‖^2 ≤ C^2 := by
    rw [show O z = 0 from rfl, sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z) _
  have hi : Integrable (fun z => ‖m z - O z‖^2) μ := by
    refine (integrable_const (C^2)).mono'
      ((hm.sub ho).norm.pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hc z
  have hu := info_shift μ ho hm measurable_id ht hi
  rw [hz, zero_add, Measure.map_id] at hu
  refine hu.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  exact (integral_mono hi (integrable_const _) hc).trans_eq (by
    rw [integral_const, probReal_univ, one_smul])

end Six.MeanDegrade
