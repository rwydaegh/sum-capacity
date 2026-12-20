import Six.EntranceRealTransport
import Six.HighDouble
import Six.OutputSecondInfo

/-! Identify the averaged diagonal divergence with the joint relative
entropy computed from an observation and its label. The label can be
reordered by a measurable equivalence. We then compare the charge for
the extra pilot before and after the increase of noise. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory InformationTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows HighExtras HeatShift Real
open scoped ENNReal ProbabilityTheory

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]

def sample (T : κ → ℝ) := a.μ ⊗ₘ a.experiment T

instance sample_prob (T : κ → ℝ) : IsProbabilityMeasure (a.sample T) := by
  let := a.prob
  unfold sample
  infer_instance

theorem cost_kl (Q T : κ → ℝ) (ht : ∀ i, 0 < T i) (hQ : ∀ i, 0 < Q i + T i) :
    2 * klDiv (a.sample T) (a.μ.prod (gaussian a.e (fun i => Q i+T i))) =
      ENNReal.ofReal (cost a.e Q a.μ a.p a.X T) := by
  let := a.prob
  have hh : Integrable (fun w => D a.e (a.p w) (a.X w) Q T) a.μ :=
    regular_refined _ _ _ a.p a.q a.x a.hp a.hq T
  rw [sample,← Measure.compProd_const,FineBlock.conditional_kl,← lintegral_const_mul' 2 _
    (by norm_num),cost,ofReal_integral_eq_lintegral_ofReal hh
      (ae_of_all _ fun _ => D_nonneg _ _ _ _ _ ht hQ)]
  refine lintegral_congr fun w => ?_
  rw [experiment_eq,Kernel.const_apply,D_kl _ _ _ _ _ ht hQ]
  have he (d : ℝ) : 2 * ENNReal.ofReal (d/2) = ENNReal.ofReal d := by
    calc
      _ = ENNReal.ofReal (2*(d/2)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = _ := by ring_nf
  exact he _

variable {A U : Type} [MeasurableSpace A] [MeasurableSpace U]
    (T : κ → ℝ) (ν : Measure U) (S : U → A) (V : U → Space n)

/-- Equality of the physical joint law with the output of the
posterior kernel, with a possible change in label coordinates. -/
def Represents : Prop := ∃ e : Ω ≃ᵐ A,
  (a.sample T).map (Prod.map e id) = ν.map (fun w => (S w,V w))

theorem Represents.loss_eq (Q : κ → ℝ) (ht : ∀ i, 0 < T i) (hQ : ∀ i, 0 < Q i + T i)
    (hs : Measurable S) (hv : Measurable V) (h : a.Represents T ν S V) :
    2 * loss ν (gaussian a.e (fun i => Q i+T i)) S V = ENNReal.ofReal (cost a.e Q a.μ a.p a.X T) := by
  let := a.prob
  obtain ⟨e,he⟩ := h
  have hm := congrArg Measure.fst he
  rw [Measure.fst_map_prodMk hs hv,Measure.fst,Measure.map_map measurable_fst
    (e.measurable.prodMap measurable_id)] at hm
  change (a.sample T).map (e ∘ Prod.fst) = _ at hm
  rw [← Measure.map_map e.measurable measurable_fst,← Measure.fst,
    sample,Measure.fst_compProd] at hm
  rw [← a.cost_kl Q T ht hQ,kl_rearrange _ _ (e.prodCongr (MeasurableEquiv.refl (Space n)))]
  unfold HighExtras.loss
  rw [← hm,← he,← Measure.map_id (μ := gaussian a.e _),Measure.map_prod_map _ _ e.measurable measurable_id,Measure.map_id]
  rfl

end Six.EntranceReal.Classes

namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory InformationTheory HighExtras HeatShift
open scoped ENNReal ProbabilityTheory

variable {Ω Ω' A B U X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace B] [Nonempty B]
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : Measure X) (R : Measure Y) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {L : Ω → A} {Z : Ω → B} {O : Ω → X} {K : Ω' → U} {F : X × Ω' → Y}

/-- Only the observation O of the interfering word can convey
information about Z to the receiver, even when the receiver retains
an arbitrary observation K of its own independent experiment. -/
theorem weak_information (hL : Measurable L) (hZ : Measurable Z) (hO : Measurable O)
    (hK : Measurable K) (hF : Measurable F) :
    loss (μ.prod ν) R (fun z => ((L z.1,K z.2),Z z.1)) (fun z => F (O z.1,z.2)) ≤
      loss (μ.prod ν) R (fun z => (L z.1,K z.2)) (fun z => F (O z.1,z.2)) +
        loss μ Q (fun w => (L w,Z w)) O := by
  have hs : Measurable (fun z : Ω × Ω' => (L z.1,K z.2)) :=
    (hL.comp measurable_fst).prodMk (hK.comp measurable_snd)
  have hy : Measurable (fun z : Ω × Ω' => F (O z.1,z.2)) :=
    hF.comp ((hO.comp measurable_fst).prodMk measurable_snd)
  unfold HighExtras.loss
  erw [OutputSecond.information_chain (μ.prod ν) R hs hy (hZ.comp measurable_fst),
    OutputSecond.information_chain μ Q hL hO hZ]
  exact add_le_add le_rfl ((NoisyDisclosure.second_disclosure μ ν hL hZ hO hK hF).trans le_add_self)

end Six.EntranceReal
