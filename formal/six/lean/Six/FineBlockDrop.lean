import Six.FineBlockHeated

/-! The diagonal residual divergence decreases when the same isotropic
increment is applied to the true reading and its reference. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α β κ ι : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype κ] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n)) (Q : κ → ℝ)
    (X : ι → Space n) (K : Kernel β (α × ι)) [IsMarkovKernel K]
    {m : α → Space n} {u t : ℝ}

private def increment (J : Measure (α × Space n)) (t : ℝ) :=
  (J.prod (normal n t)).map (fun z => (z.1.1,z.1.2 + z.2))

private theorem kl_increment (P R : Measure (α × Space n)) [IsFiniteMeasure P] [IsFiniteMeasure R]
    (t : ℝ) : klDiv (increment P t) (increment R t) ≤ klDiv P R := by
  have hm : Measurable (fun z : (α × Space n) × Space n => (z.1.1,z.1.2 + z.2)) := by fun_prop
  refine (klDiv_map_le (P.prod (normal n t)) (R.prod (normal n t)) hm).trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left P R
    (Kernel.const (α × Space n) (normal n t))

private theorem increment_prod (ρ : Measure α) [IsProbabilityMeasure ρ]
    (hQ : ∀ i, 0 ≤ Q i) (ht : 0 ≤ t) :
    increment (ρ.prod (HeatBlocks.gaussian e Q)) t =
      ρ.prod (HeatBlocks.gaussian e (fun j => Q j + t)) := by
  have hp := ((MeasurePreserving.id ρ).prod (gaussian_add e Q (fun _ => t) hQ (fun _ => ht))).comp
    (measurePreserving_prodAssoc ρ (HeatBlocks.gaussian e Q) (HeatBlocks.gaussian e (fun _ => t)))
  rw [increment, ← gaussian_const e t]
  exact hp.map_eq

private theorem increment_heated (hm : Measurable m) (hu : 0 ≤ u) (ht : 0 ≤ t) (i : β) :
    increment (heated X K hm u i) t = heated X K hm (u+t) i := by
  have hg : MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((normal n u).prod (normal n t)) (normal n (u+t)) := by
    have he : GaussianInputs.mix (n := n) 1 = fun z => z.1 + z.2 := by funext z; simp [GaussianInputs.mix]
    simpa only [he, one_pow, one_mul] using (mix_law (n := n) 1 hu ht)
  have hp := ((MeasurePreserving.id (K i)).prod hg).comp
    (measurePreserving_prodAssoc (K i) (normal n u) (normal n t))
  have hk : Measurable (fun z : (α × Space n) × Space n => (z.1.1,z.1.2 + z.2)) := by fun_prop
  have hr := residual_meas X hm
  have h := Measure.map_prod_map ((K i).prod (normal n u)) (normal n t) hr measurable_id
  rw [Measure.map_id] at h
  rw [increment, heated_eq, heated_eq, h, Measure.map_map hk (hr.prodMap measurable_id),
    ← hp.map_eq, Measure.map_map hr hp.measurable]
  congr 1
  funext z
  exact Prod.ext rfl (add_assoc _ _ _)

theorem divergence_anti (hm : Measurable m) (hu : 0 ≤ u) (hut : u ≤ t)
    (hQ : ∀ i, 0 ≤ Q i) (i : β) :
    divergence e (fun j => Q j + t) (heated X K hm t i) ≤
      divergence e (fun j => Q j + u) (heated X K hm u i) := by
  let ρ := (K i).map Prod.fst
  have hp : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hi := kl_increment (heated X K hm u i)
    (ρ.prod (HeatBlocks.gaussian e (fun j => Q j + u))) (t-u)
  rw [increment_heated X K hm hu (sub_nonneg.mpr hut), add_sub_cancel,
    increment_prod e _ ρ (fun j => add_nonneg (hQ j) hu) (sub_nonneg.mpr hut),
    show (fun j => Q j + u + (t-u)) = fun j => Q j + t by funext j; ring] at hi
  rw [divergence, divergence, heated_fst, heated_fst]
  exact mul_le_mul_right hi 2

end Six.FineBlock
