import Six.EntranceRealPilots

/-! Independent symbols can be sampled after gathering the two pilot
labels into a single observation. This works also for the first stage
of the experiment, when the labels themselves are sampled. -/

noncomputable section
namespace Six.EntranceReal.Pilots

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.ShiftLaw
open scoped ENNReal ProbabilityTheory

variable {A B C I J : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace I] [MeasurableSpace J]

theorem merge {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (K : Kernel A I) (L : Kernel B J) (M : Kernel C (I × J))
    [IsMarkovKernel K] [IsMarkovKernel L] [IsMarkovKernel M]
    {f : A × B → C} (hf : MeasurePreserving f (μ.prod ν) ρ)
    (he : ∀ a b, M (f (a,b)) = (K a).prod (L b)) :
    MeasurePreserving (fun z : (A × I) × (B × J) => (f (z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ ⊗ₘ K).prod (ν ⊗ₘ L)) (ρ ⊗ₘ M) := by
  have hm : Measurable (fun z : (A × I) × (B × J) => (f (z.1.1,z.2.1),(z.1.2,z.2.2))) :=
    (hf.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)
  refine ⟨hm,Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have hh := hg.comp hm
  have hr := hg.lintegral_kernel_prod_right' (κ := M)
  erw [lintegral_map hg hm,lintegral_prod _ hh.aemeasurable,
    Measure.lintegral_compProd hh.lintegral_prod_right',Measure.lintegral_compProd hg,
    ← hf.map_eq,lintegral_map hr hf.measurable,
    lintegral_prod _ (hr.comp hf.measurable).aemeasurable]
  refine lintegral_congr fun a => ?_
  let G (i : I) (b : B) := ∫⁻ j, g (f (a,b),(i,j)) ∂L b
  have ht : Measurable (Function.uncurry G) := by
    have hu : Measurable (fun z : (I × B) × J => g (f (a,z.1.2),(z.1.1,z.2))) :=
      hg.comp ((hf.measurable.comp (measurable_const.prodMk measurable_fst.snd)).prodMk
        (measurable_fst.fst.prodMk measurable_snd))
    exact hu.lintegral_kernel_prod_right' (κ := Kernel.prodMkLeft I L)
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := K a) (ν := ν) (f := G)
    ht.aemeasurable).trans ?_)
  · refine lintegral_congr fun i => ?_
    have ht' : Measurable (fun z : B × J => g (f (a,z.1),(i,z.2))) :=
      hg.comp ((hf.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
        (measurable_const.prodMk measurable_snd))
    exact Measure.lintegral_compProd ht'
  · refine lintegral_congr fun b => ?_
    simp only [Function.comp_apply,he]
    have hu : Measurable (fun z : I × J => g (f (a,b),z)) := hg.comp measurable_prodMk_left
    exact (lintegral_prod _ hu.aemeasurable).symm

variable [Fintype I] [Fintype J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]

private theorem atom (p : Law I) (i : I) : p.dist {i} = ENNReal.ofReal (p.prob i) := by
  classical
  simp [Law.dist,Set.indicator,Set.mem_singleton_iff]

theorem mix_dist (p : Law I) (q : Law J) : (mix p q).dist = p.dist.prod q.dist := by
  apply Measure.ext_of_singleton
  rintro ⟨i,j⟩
  rw [atom,← Set.singleton_prod_singleton,Measure.prod_prod,atom,atom]
  exact ENNReal.ofReal_mul (p.nonneg i)

end Six.EntranceReal.Pilots
