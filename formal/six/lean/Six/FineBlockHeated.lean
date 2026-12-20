import Six.FineBlockConditional

/-! Add fresh isotropic noise to a finite input while retaining the
possibly continuous label. The source information is uniformly finite
for all posterior distributions of the input and label. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α β κ ι : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype κ] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (X : ι → Space n) (K : Kernel β (α × ι)) [IsMarkovKernel K]
    (m : α → Space n) {t : ℝ}

def residual (z : (α × ι) × Space n) := (z.1.1, X z.1.2 - m z.1.1 + z.2)

variable {m}

theorem residual_meas (hm : Measurable m) : Measurable (residual X m) :=
  measurable_fst.fst.prodMk ((((measurable_of_finite X).comp measurable_fst.snd).sub
    (hm.comp measurable_fst.fst)).add measurable_snd)

def heated (_hm : Measurable m) (t : ℝ) :=
  (K.prod (Kernel.const β (normal n t))).map (residual X m)

instance heated_markov (hm : Measurable m) (t : ℝ) : IsMarkovKernel (heated X K hm t) :=
  Kernel.IsMarkovKernel.map _ (residual_meas X hm)

theorem heated_eq (hm : Measurable m) (t : ℝ) (i : β) :
    heated X K hm t i = ((K i).prod (normal n t)).map (residual X m) := by
  rw [heated, Kernel.map_apply _ (residual_meas X hm), Kernel.prod_apply, Kernel.const_apply]

theorem heated_fst (hm : Measurable m) (t : ℝ) (i : β) :
    (heated X K hm t i).fst = (K i).map Prod.fst := by
  rw [heated_eq, Measure.fst, Measure.map_map measurable_fst (residual_meas X hm)]
  change ((K i).prod (normal n t)).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

theorem heated_restore (hm : Measurable m) (t : ℝ) (i : β) :
    restore (heated X K hm t i) m = added (K i) (X ∘ Prod.snd) Prod.fst t := by
  have hr : Measurable (fun z : α × Space n => (m z.1 + z.2,z.1)) :=
    ((hm.comp measurable_fst).add measurable_snd).prodMk measurable_fst
  rw [restore, heated_eq, Measure.map_map hr (residual_meas X hm), added]
  simp only [Function.comp_def, residual, ← add_assoc, add_sub_cancel]

variable [StandardBorelSpace α] [Nonempty α]

theorem source_bound (hm : Measurable m) (ht : 0 < t) (i : β) :
    ListIndex.info (restore (heated X K hm t i) m) (heated X K hm t i).fst ≤
      ENNReal.ofReal ((∑ j, ‖X j‖^2) / (2*t)) := by
  let V : α × ι → Space n := X ∘ Prod.snd
  let O : α × ι → Space n := fun _ => 0
  have hV : Measurable V := (measurable_of_finite X).comp measurable_snd
  have hO : Measurable O := measurable_const
  have he : joint (K i) O Prod.fst = ((K i).map O).prod ((K i).map Prod.fst) :=
    (indepFun_const_left (0 : Space n) Prod.fst).map_prod_eq_prod_map_map
      hO.aemeasurable measurable_fst.aemeasurable
  have hz : ListIndex.info (joint (K i) O Prod.fst) ((K i).map Prod.fst) = 0 := by
    have hr : (joint (K i) O Prod.fst).fst = (K i).map O :=
      Measure.fst_map_prodMk hO measurable_fst
    rw [ListIndex.info, hr, he, klDiv_self]
  have hb (z : α × ι) : ‖V z - O z‖^2 ≤ ∑ j, ‖X j‖^2 := by
    simp only [V, O, Function.comp_apply, sub_zero]
    exact single_le_sum (f := fun j => ‖X j‖^2) (fun j _ => sq_nonneg _) (mem_univ _)
  have hi : Integrable (fun z => ‖V z - O z‖^2) (K i) := by
    refine (integrable_const (∑ j, ‖X j‖^2)).mono'
      ((hV.sub hO).norm.pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb z
  have hu := info_shift (K i) hO hV measurable_fst ht hi
  rw [hz, zero_add] at hu
  rw [heated_restore, heated_fst]
  refine hu.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  exact (integral_mono hi (integrable_const _) hb).trans_eq (by
    rw [integral_const, probReal_univ, one_smul])

theorem source_finite (hm : Measurable m) (ht : 0 < t) (ν : Measure β) [IsProbabilityMeasure ν] :
    (∫⁻ i, ListIndex.info (restore (heated X K hm t i) m) (heated X K hm t i).fst ∂ν) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (source_bound X K hm ht) (μ := ν))
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_ne_top

end Six.FineBlock
