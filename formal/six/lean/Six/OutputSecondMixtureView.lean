import Six.OutputSecondMixture
import Six.OutputSecondClasses

/-! A single joint generation identity supplies both uses of the
posterior and the finiteness of the disclosure charges. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  PilotCharge Comparison Real
open scoped ENNReal ProbabilityTheory

variable {n b : ℕ} (x : Word n) (k : Constants)
    (F : Design x) (s : Labels x k F)
    (hs : Measurable (fun z => (s z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))
    {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [StandardBorelSpace U] [Nonempty U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : V ≃ᵐ Space b × Space F.dimV)
    {C : Ω → U} {O : Ω → V} {L : Ω → Tag x F} {Z : Ω → Space F.dimV}
    {I : Ω → Fin F.count} {M : U × Tag x F → Space b} {W : Ω → Space b} {t : ℝ}

local notation "S" => (fun z => (C z,L z))
local notation "X" => (Prod.fst ∘ G ∘ O)
local notation "Y" => (Prod.snd ∘ G ∘ O)
local notation "T" => (fun z : (U × Tag x F) × Space b => Prod.snd (Prod.fst z))
local notation "J" => (fun z => (S z,X z))
local notation "K" => PilotSeed.postKernel s hp
local notation "ρ" => stdGaussian (Space F.dimV)

set_option maxHeartbeats 320000 in
theorem mixture_view (hc : Measurable C) (hl : Measurable L) (ho : Measurable O)
    (hi : Measurable I) (hz : Measurable Z)
    (hL : μ.map L = tagLaw x k F s hs)
    (hj : μ.map (fun ω => ((J ω,I ω),Z ω)) =
      ((μ.map J) ⊗ₘ (K).comap T measurable_fst.snd).prod ρ)
    (hm : Measurable M) (hm' : MemLp (M ∘ S) 2 μ)
    (hw : MeasurePreserving W μ (stdGaussian (Space b))) (hw' : IndepFun W S μ)
    (ht : 0 < t) (hx : ∀ z, X z = √t • W z + M (S z))
    (he : ∀ z, Y z = F.symbol (I z) + Z z) :
    mi μ O S ≠ ∞ ∧
    MeasurePreserving (fun z => ((L z,I z),Z z)) μ ((tableLaw x k F s hs hp).prod ρ) ∧
    MeasurePreserving Z μ ρ ∧ IndepFun Z (fun z => (J z,I z)) μ ∧
    (MemLp Y 2 μ → conditionalKL μ Y J 1 ≠ ∞ →
      conditionalH μ Y J 1 = ∫ y, postH x k F s y ∂law x k F) := by
  let R := (μ.map J) ⊗ₘ (K).comap T measurable_fst.snd
  have hS := hc.prodMk hl
  have hJ : Measurable J := hS.prodMk (G.measurable.comp ho).fst
  let : IsProbabilityMeasure (μ.map J) :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure R := by unfold R; infer_instance
  have hT : MeasurePreserving T (μ.map J) (tagLaw x k F s hs) := by
    refine ⟨measurable_fst.snd,?_⟩
    rw [Measure.map_map measurable_fst.snd hJ]
    exact hL
  have hu : MeasurePreserving (fun z => ((J z,I z),Z z)) μ (R.prod ρ) :=
    ⟨(hJ.prodMk hi).prodMk hz,hj⟩
  have hn : MeasurePreserving Z μ ρ := measurePreserving_snd.comp hu
  have hind : IndepFun (fun z => (J z,I z)) Z μ :=
    (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.comp hu).hasLaw hn.hasLaw).mpr hu.hasLaw
  refine ⟨joint_finite μ G F.symbol hS hi ho hm hm' hw hw' ht hx hn hind.symm he,?_,hn,hind.symm,?_⟩
  · exact drop_labels μ K (tagLaw x k F s hs) ρ measurable_fst.snd hT hu
  · exact noisy_tag x k F s hs hp μ measurable_fst.snd hJ (G.measurable.comp ho).snd hi hz
      hj he hT

end Six.OutputSecond
