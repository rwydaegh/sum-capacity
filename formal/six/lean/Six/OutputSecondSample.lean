import Six.OutputSecondContinue
import Six.OutputSecondDisclose

/-! Independent sample representation of the retained observations.
The sample for the interfering word may carry further auxiliary
variables. Only its noisy word and its disclosures are used here. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory

variable {Ω Ξ U V : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : Ω → U} {Z : Ω → V}

theorem extend_indep (hc : Measurable C) (hz : Measurable Z) (hi : IndepFun C Z μ) :
    IndepFun (fun w : Ω × Ξ => (C w.1,w.2)) (Z ∘ Prod.fst) (μ.prod ν) := by
  let P := μ.map C
  let R := μ.map Z
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  have hp : MeasurePreserving (fun w => (C w,Z w)) μ (P.prod R) :=
    ⟨hc.prodMk hz,hi.map_prod_eq_prod_map_map hc.aemeasurable hz.aemeasurable⟩
  have hs : MeasurePreserving (fun z : (U × V) × Ξ => ((z.1.1,z.2),z.1.2))
      ((P.prod R).prod ν) ((P.prod ν).prod R) :=
    ((measurePreserving_prodAssoc P ν R).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id P).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc P R ν))
  have hj := hs.comp (hp.prod (MeasurePreserving.id ν))
  have hf : MeasurePreserving (fun w : Ω × Ξ => (C w.1,w.2)) (μ.prod ν) (P.prod ν) :=
    measurePreserving_fst.comp hj
  have hg : MeasurePreserving (Z ∘ Prod.fst) (μ.prod ν) R := measurePreserving_snd.comp hj
  exact (indepFun_iff_hasLaw_prodMk_prod hf.hasLaw hg.hasLaw).mpr hj.hasLaw

variable {n l m r : ℕ} (x : Word n) {I : Ξ → x.I} {N : Ξ → Space l}
    {O : Ω → Space r × Space m} {θ : ℝ} (a : ℝ)
    (lo : x.I → Space l) (rest : x.I → Space r) (act : x.I → Space m)

def result (z : (Space r × Space m) × x.I) :=
  (rest z.2 + a • z.1.1, act z.2 + a • z.1.2)

theorem result_measurable : Measurable (result x a rest act) :=
  (((measurable_of_finite rest).comp measurable_snd).add
    (measurable_fst.fst.const_smul a)).prodMk
      (((measurable_of_finite act).comp measurable_snd).add (measurable_fst.snd.const_smul a))

local notation "T" => (fun z : Ω × Ξ => result x a rest act (O (Prod.fst z),I (Prod.snd z)))
local notation "L" => (fun z : Ω × Ξ => lo (I (Prod.snd z)) + N (Prod.snd z))

set_option maxHeartbeats 60000 in
theorem cost_sample [Nonempty U] [StandardBorelSpace U]
    (ho : Measurable O) (hc : Measurable C) (h : Draw x ν I N θ) :
    mi (μ.prod ν) (fun z => (L z,C z.1)) T ≤ mi (μ.prod ν) L T + mi μ O C := by
  obtain ⟨hi,hn⟩ := Draw.facts x h
  have hy : Measurable (fun z : (Space r × Space m) × Ξ =>
      result x a rest act (z.1,I z.2)) :=
    (result_measurable x a rest act).comp (measurable_fst.prodMk (hi.measurable.comp measurable_snd))
  have hl : Measurable (fun z => lo (I z) + N z) := ((measurable_of_finite lo).comp hi.measurable).add hn
  have he := disclose μ ν ho hc hy hl
  exact he

variable {κ : Type} [Fintype κ] [DecidableEq κ] (y : Word n)
    (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    (G : Space (Fintype.card A) ≃ₗᵢ[ℝ] Space l)
    (F : Space (Fintype.card (Aᶜ : Finset κ)) ≃ᵐ Space r × Space m)

local notation "W" => FrameLabel.project e Aᶜ
local notation "Q" => FrameLabel.project e A

set_option maxHeartbeats 84000 in
theorem sample_law (ho : MeasurePreserving O μ ((y.law 1).map (fun z => F (W z))))
    (h : Draw x ν I N θ)
    (hg : (normal (Fintype.card A) θ).map G = normal l θ)
    (hlo : ∀ i, G (Q (x.X i)) = lo i)
    (hrest : ∀ i, F (W (x.X i)) = (rest i,act i))
    (hadd : ∀ z z', F (z+z') = F z + F z')
    (hsmul : ∀ z, F (a • z) = a • F z) :
    (pilot x y e A a θ).map (G.toMeasurableEquiv.prodCongr F) =
      (μ.prod ν).map (fun z => (L z,T z)) := by
  let f := fun z : (Space r × Space m) × x.I × Space l =>
    (lo z.2.1 + z.2.2,result x a rest act (z.1,z.2.1))
  have hf : Measurable f :=
    (((measurable_of_finite lo).comp measurable_snd.fst).add measurable_snd.snd).prodMk
      ((result_measurable x a rest act).comp (measurable_fst.prodMk measurable_snd.fst))
  have hw : Measurable (fun z => F (W z)) :=
    F.measurable.comp (W).continuous_of_finiteDimensional.measurable
  have hn : MeasurePreserving G (normal (Fintype.card A) θ) (normal l θ) :=
    ⟨G.continuous.measurable,hg⟩
  have hp := ((hw.measurePreserving (y.law 1)).prod ((MeasurePreserving.id x.p.dist).prod hn)).comp
    (measurePreserving_prodAssoc (y.law 1) x.p.dist (normal (Fintype.card A) θ))
  unfold Draw at h
  have hr := ho.prod h
  have he := (congrArg (Measure.map f) hp.map_eq).trans (congrArg (Measure.map f) hr.map_eq).symm
  rw [Measure.map_map hf hp.measurable, Measure.map_map hf hr.measurable] at he
  have hu : Measurable (fun z : (Space n × x.I) × Space (Fintype.card A) =>
      (Q (x.X z.1.2) + z.2,measured x e A a z.1)) :=
    (((measurable_of_finite (Q ∘ x.X)).comp measurable_fst.snd).add
      measurable_snd).prodMk ((measured_measurable x e A a).comp measurable_fst)
  refine Eq.trans ?_ he
  unfold pilot HeatShift.observation
  erw [Measure.map_map (G.toMeasurableEquiv.prodCongr F).measurable hu]
  congr 1
  funext z
  change (G (Q (x.X z.1.2) + z.2), F (W (x.X z.1.2) + a • W z.1.1)) =
    (lo z.1.2 + G z.2, result x a rest act (F (W z.1.1),z.1.2))
  rw [map_add,hlo,hadd,hsmul,hrest]
  rfl

end Six.OutputSecond
