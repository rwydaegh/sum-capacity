import Six.FineBlockMean

/-! Measurability of the information profiles for an arbitrary side
observation. Kernel Radon–Nikodym derivatives provide jointly measurable
versions. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α β κ Ω : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
  [Fintype κ] {n : ℕ}

theorem measurable_kl [StandardBorelSpace Ω] (K P : Kernel β Ω)
    [IsFiniteKernel K] [IsFiniteKernel P] :
    Measurable (fun i => klDiv (K i) (P i)) := by
  classical
  let F (z : β × Ω) := ENNReal.ofReal (klFun (K.rnDeriv P z.1 z.2).toReal)
  have hf : Measurable F :=
    (measurable_klFun.comp (K.measurable_rnDeriv P).ennreal_toReal).ennreal_ofReal
  have he : (fun i => klDiv (K i) (P i)) = fun i =>
      if K i ≪ P i then ∫⁻ y, F (i,y) ∂P i else ∞ := by
    funext i
    by_cases h : K i ≪ P i
    · rw [ite_eq_left h, klDiv_eq_lintegral_klFun_of_ac h]
      refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := P) (a := i)] with y hy
      simp only [F, hy]
    · rw [ite_eq_right h, klDiv_of_not_ac h]
  rw [he]
  exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous K P)
    (hf.lintegral_kernel_prod_right' (κ := P)) measurable_const

variable [StandardBorelSpace α]

theorem measurable_info (K : Kernel β (Space n × α)) (P : Kernel β α)
    [IsFiniteKernel K] [IsFiniteKernel P] :
    Measurable (fun i => ListIndex.info (K i) (P i)) := by
  have hh := measurable_kl K (K.fst.prod P)
  simpa only [Kernel.prod_apply, Kernel.fst_apply, Measure.fst, ListIndex.info] using hh

variable (e : OrthonormalBasis κ ℝ (Space n)) (T : κ → ℝ)
  (K : Kernel β (α × Space n)) [IsMarkovKernel K]

theorem measurable_divergence : Measurable (fun i => divergence e T (K i)) := by
  have hh := measurable_kl K (K.fst.prod (Kernel.const β (HeatBlocks.gaussian e T)))
  simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.fst_apply] at hh
  exact measurable_const.mul hh

theorem measurable_restored {m : α → Space n} (hm : Measurable m) :
    Measurable (fun i => ListIndex.info (restore (K i) m) (K i).fst) := by
  have hr : Measurable (fun z : α × Space n => (m z.1 + z.2,z.1)) :=
    ((hm.comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have hh := measurable_info (K.map (fun z => (m z.1+z.2,z.1))) K.fst
  simpa only [Kernel.map_apply _ hr, Kernel.fst_apply, Measure.fst, restore] using hh

theorem measurable_meanRead {m : α → Space n} (hm : Measurable m) :
    Measurable (fun i => meanRead e T (K i) m) := by
  let P := K.fst.prod (Kernel.const β (HeatBlocks.gaussian e T))
  have hr : Measurable (fun z : α × Space n => (m z.1 + z.2,id z.1)) :=
    ((hm.comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have hh := measurable_info (P.map (fun z => (m z.1+z.2,id z.1))) K.fst
  simp only [P, Kernel.map_apply _ hr, Kernel.prod_apply, Kernel.const_apply,
    Kernel.fst_apply] at hh
  exact measurable_const.mul hh.ennreal_toReal

end Six.FineBlock
