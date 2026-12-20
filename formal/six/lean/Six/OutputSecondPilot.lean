import Six.OutputSecondDirect
import Six.OutputSecondInfo

/-! The two subtracted terms after the shift into the direct pilot.
The first is the joint pilot divergence. The second keeps the
information about the other receiver readings. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal

variable {Ω U W : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {X : Ω → Space n} {C : Ω → W} (p θ : ℝ)

def keptInfo (L : Ω → U) (X : Ω → Space n) (C : Ω → W) :=
  conditionalInfo (μ.prod (normal n θ)) (L ∘ Prod.fst)
    (fun z => X z.1 + z.2) (C ∘ Prod.fst)

theorem after_chain (Q : Measure U) [IsProbabilityMeasure Q]
    (hl : Measurable L) (hx : Measurable X) (hc : Measurable C) :
    klDiv (μ.map L) Q + afterKL μ X (fun ω => (L ω,C ω)) p θ =
      klDiv ((HeatShift.observation μ X L (normal n θ)).map Prod.swap) (Q.prod (normal n (p+θ))) +
        keptInfo μ θ L X C := by
  let V := fun ω => (L ω,C ω)
  let N := normal n θ
  let ρ := μ.prod N
  let Y := fun z : Ω × Space n => X z.1 + z.2
  have hv : Measurable V := hl.prodMk hc
  have hy : Measurable Y := (hx.comp measurable_fst).add measurable_snd
  have h := information_chain ρ (normal n (p+θ)) (hl.comp measurable_fst)
    hy (hc.comp measurable_fst)
  have he {A : Type} [MeasurableSpace A] (T : Ω → A) (ht : Measurable T) :
      ρ.map (T ∘ Prod.fst) = μ.map T := by
    rw [← Measure.map_map ht measurable_fst, ← Measure.fst, Measure.fst_prod]
  let J := (HeatShift.observation μ X L N).map Prod.swap
  have hj : J = ρ.map (fun z => (L z.1,Y z)) := by
    unfold J HeatShift.observation
    erw [Measure.map_map measurable_swap (hy.prodMk (hl.comp measurable_fst))]
    rfl
  have hj₁ : J.fst = μ.map L := by
    rw [hj]
    exact (Measure.fst_map_prodMk (hl.comp measurable_fst) hy).trans (he L hl)
  let : IsProbabilityMeasure J := by
    rw [hj]
    exact (Measure.isProbabilityMeasure_map_iff
      ((hl.comp measurable_fst).prodMk hy).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (HeatShift.observation μ X V N) :=
    (Measure.isProbabilityMeasure_map_iff
      (hy.prodMk (hv.comp measurable_fst)).aemeasurable).mpr inferInstance
  have ha : afterKL μ X V p θ =
      klDiv (ρ.map (fun z => (V z.1,Y z))) ((μ.map V).prod (normal n (p+θ))) := by
    erw [afterKL,← HeatShift.swap, Measure.prod_swap,HeatShift.observation,
      Measure.map_map measurable_swap (hy.prodMk (hv.comp measurable_fst))]
    rfl
  have hb : afterKL μ X V p θ =
      klDiv J ((μ.map L).prod (normal n (p+θ))) + keptInfo μ θ L X C := by
    rw [ha,hj,← he V hv,← he L hl]
    exact h
  change klDiv (μ.map L) Q + afterKL μ X V p θ =
    klDiv J (Q.prod (normal n (p+θ))) + keptInfo μ θ L X C
  rw [LowDisintegrate.chain J Q, LowDisintegrate.conditionalKL_eq, hj₁,hb,add_assoc]

end Six.OutputSecond
