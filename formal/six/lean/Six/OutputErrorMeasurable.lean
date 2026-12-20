import Six.OutputErrorDisclosure
import Six.FineBlockKernel

/-! # Measurability of conditional information through a kernel

A joint version of the conditional law of the tags gives a measurable
reference kernel. On each pilot fiber this law agrees almost everywhere
with the conditional law computed separately in that fiber.
-/

noncomputable section
namespace Six.OutputError

open Letters.Channel MeasureTheory ProbabilityTheory HeatShift
open scoped ENNReal ProbabilityTheory

variable {α β Ω : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace Ω] {n m : ℕ}

theorem conditional_meas (κ : Kernel β Ω) [IsMarkovKernel κ]
    {U : Ω → Space n} {Y : Ω → Space m} {L : Ω → α}
    (hU : Measurable U) (hY : Measurable Y) (hL : Measurable L) :
    Measurable (fun b => conditionalInfo (κ b) U Y L) := by
  let J := κ.map (fun ω => (U ω,L ω))
  let M := κ.map (fun ω => (U ω,Y ω))
  let R := κ.map (fun ω => ((U ω,Y ω),L ω))
  have hJ : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ (hU.prodMk hL)
  have hM : IsMarkovKernel M := Kernel.IsMarkovKernel.map _ (hU.prodMk hY)
  have hR : IsMarkovKernel R := Kernel.IsMarkovKernel.map _ ((hU.prodMk hY).prodMk hL)
  let C : Kernel (β × Space n × Space m) α := (Kernel.condKernel J).comap
    (fun z : β × Space n × Space m => (z.1,z.2.1))
    (measurable_fst.prodMk measurable_snd.fst)
  have he (b : β) : (M ⊗ₖ C) b = ((κ b).map (fun ω => (U ω,Y ω))) ⊗ₘ
      Kernel.prodMkRight (Space m) (condDistrib L U (κ b)) := by
    have hc : (M ⊗ₖ C) b = M b ⊗ₘ C.comap (fun z => (b,z)) measurable_prodMk_left := by
      ext s hs
      rw [Kernel.compProd_apply hs,Measure.compProd_apply hs]
      rfl
    rw [hc,show M b = _ from Kernel.map_apply κ (hU.prodMk hY) b]
    apply Measure.compProd_congr
    have hh := Kernel.condKernel_apply_eq_condKernel J b
    have h₀ : J.fst b = ((κ b).map (fun ω => (U ω,Y ω))).map Prod.fst := by
      rw [Kernel.fst_apply,show J b = _ from Kernel.map_apply κ (hU.prodMk hL) b,
        Measure.map_map measurable_fst (hU.prodMk hL),Measure.map_map measurable_fst (hU.prodMk hY)]
      rfl
    have hz : (J b).condKernel = condDistrib L U (κ b) := by
      unfold condDistrib
      congr 1
      exact Kernel.map_apply κ (hU.prodMk hL) b
    rw [h₀,hz] at hh
    exact ae_of_ae_map measurable_fst.aemeasurable hh
  have hh := FineBlock.measurable_kl R (M ⊗ₖ C)
  have hr (b : β) : R b = (κ b).map (fun ω => ((U ω,Y ω),L ω)) :=
    Kernel.map_apply _ ((hU.prodMk hY).prodMk hL) _
  simp_rw [he,hr] at hh
  exact hh

end Six.OutputError
