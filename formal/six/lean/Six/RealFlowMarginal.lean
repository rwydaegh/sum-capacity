import Six.EntranceRealDrawLaw

/-! The two joint marginals of the conditional transport retain the
same label. The second marginal has independent Gaussian noise. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters.Channel Comparison Comparison.TwoRows
open scoped ProbabilityTheory

variable {ι J A : Type} [Fintype ι] [Fintype J] [MeasurableSpace A]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    (a : Classes ι J (Space n) A) (k : Constants) (v : Reference) (b : Heats) (u : ℝ)

local notation "D" => (A × ι) × Space n
local notation "T" => a.S k v b u

theorem draw_residual :
    HasLaw (fun z : D => (z.1.1,a.residual k v b u z))
      (a.μ ⊗ₘ a.experiment (T)) a.draw :=
  (a.sample_law T).hasLaw

variable {a k v b u} (c : Plan a k v b u)

omit [MeasurableSingletonClass ι] in
theorem Plan.left_law :
    HasLaw (fun z => (z.1,z.2.1)) (a.μ ⊗ₘ a.experiment (a.S k v b u)) (a.μ ⊗ₘ c.K) := by
  let := a.prob
  have he : c.K.map Prod.fst = a.experiment (a.S k v b u) :=
    Kernel.ext fun w => (Kernel.map_apply c.K measurable_fst w).trans (c.first w)
  refine ⟨(measurable_fst.prodMk measurable_snd.fst).aemeasurable,?_⟩
  change (a.μ ⊗ₘ c.K).map (Prod.map id Prod.fst) = _
  rw [← Measure.compProd_map measurable_fst,he]

omit [MeasurableSingletonClass ι] in
theorem Plan.right_law :
    HasLaw (fun z => (z.1,z.2.2))
      (a.μ.prod (gaussian a.e (a.reference k v b u))) (a.μ ⊗ₘ c.K) := by
  let := a.prob
  have he : c.K.map Prod.snd = Kernel.const A (gaussian a.e (a.reference k v b u)) :=
    Kernel.ext fun w => (Kernel.map_apply c.K measurable_snd w).trans (c.second w)
  refine ⟨(measurable_fst.prodMk measurable_snd.snd).aemeasurable,?_⟩
  change (a.μ ⊗ₘ c.K).map (Prod.map id Prod.snd) = _
  rw [← Measure.compProd_map measurable_snd,he,Measure.compProd_const]

end Six.EntranceReal.Classes
