import Six.OutputSecondObservation
import Six.OutputSecondCombine

/-! View the same clean sample in the receiver coordinates and in
the original pilot coordinates. Both Gaussian reference entropies
are computed from the same projected finite word. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal

variable {Ω U V W D : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] [MeasurableSpace D] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C : Ω → U} {O : Ω → V} {N : Ω → D}

theorem mi_swap (hc : Measurable C) (ho : Measurable O) :
    mi μ C O = mi μ O C := by
  let : IsProbabilityMeasure (μ.map O) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  exact flip_given μ (μ.map O) hc ho

theorem mi_view (F : V ≃ᵐ W) (hc : Measurable C) (ho : Measurable O) :
    mi μ C (F ∘ O) = mi μ O C := by
  let : IsProbabilityMeasure (μ.map C) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map O) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (C z,O z))) :=
    (Measure.isProbabilityMeasure_map_iff (hc.prodMk ho).aemeasurable).mpr inferInstance
  have he := kl_rearrange (μ.map (fun z => (C z,O z))) ((μ.map C).prod (μ.map O))
    ((MeasurableEquiv.refl U).prodCongr F)
  have hp := Measure.map_prod_map (μ.map C) (μ.map O) measurable_id F.measurable
  rw [Measure.map_id,Measure.map_map F.measurable ho] at hp
  rw [Measure.map_map ((MeasurableEquiv.refl U).prodCongr F).measurable (hc.prodMk ho)] at he
  erw [← hp] at he
  exact he.symm.trans (mi_swap μ hc ho)

variable [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace D] [Nonempty D]
    {b m n : ℕ} (x : Word n) (J : Space n ≃ᵐ V)
    (F G : V ≃ᵐ Space b × Space m)

local notation "CN" => (fun z => (C z,N z))
local notation "X" => (Prod.fst ∘ F ∘ O)
local notation "Y" => (Prod.snd ∘ F ∘ O)
local notation "X₀" => (Prod.fst ∘ G ∘ O)
local notation "Y₀" => (Prod.snd ∘ G ∘ O)

omit [IsProbabilityMeasure μ] in
private theorem view_law (ho : Measurable O)
    (hj : (x.law 1).map J = μ.map O) (hs : n = b+m)
    (hn : ∀ z, ‖(F (J z)).1‖^2 + ‖(F (J z)).2‖^2 = ‖z‖^2)
    (hf : ((normal n 1).map J).map F = (normal b 1).prod (normal m 1)) :
    MemLp X 2 μ ∧ MemLp Y 2 μ ∧
    klDiv (μ.map (F ∘ O)) ((normal b 1).prod (normal m 1)) ≠ ∞ ∧
    pairH μ X Y 1 1 = x.H 1 := by
  have h : (x.law 1).map (J.trans F) = μ.map (F ∘ O) := by
    rw [← Measure.map_map F.measurable ho,← hj,Measure.map_map F.measurable J.measurable]
    rfl
  rw [Measure.map_map F.measurable J.measurable] at hf
  exact split_output μ x (J.trans F) one_pos (F.measurable.comp ho).fst
    (F.measurable.comp ho).snd hs hn hf h

theorem joint_price (hc : Measurable C) (ho : Measurable O) (hn : Measurable N)
    (hj : (x.law 1).map J = μ.map O) (hs : n = b+m)
    (hnf : ∀ z, ‖(F (J z)).1‖^2 + ‖(F (J z)).2‖^2 = ‖z‖^2)
    (hng : ∀ z, ‖(G (J z)).1‖^2 + ‖(G (J z)).2‖^2 = ‖z‖^2)
    (hf : ((normal n 1).map J).map F = (normal b 1).prod (normal m 1))
    (hg : ((normal n 1).map J).map G = (normal b 1).prod (normal m 1))
    (hi : mi μ O CN ≠ ∞) :
    mi μ O C ≠ ∞ ∧ conditionalInfo μ (fun z => (C z,X z)) Y N ≠ ∞ ∧
    MemLp X 2 μ ∧ conditionalKL μ X CN 1 ≠ ∞ ∧
    MemLp Y₀ 2 μ ∧ conditionalKL μ Y₀ (fun z => (CN z,X₀ z)) 1 ≠ ∞ ∧
    2 * (mi μ O C).toReal + sideH μ C X 1 +
      2 * (conditionalInfo μ (fun z => (C z,X z)) Y N).toReal =
      x.H 1 - conditionalH μ Y₀ (fun z => (CN z,X₀ z)) 1 +
        (conditionalH μ X CN 1 - conditionalH μ X₀ CN 1) := by
  have hx : Measurable X := (F.measurable.comp ho).fst
  have hy : Measurable Y := (F.measurable.comp ho).snd
  have hx₀ : Measurable X₀ := (G.measurable.comp ho).fst
  have hy₀ : Measurable Y₀ := (G.measurable.comp ho).snd
  have hcn := hc.prodMk hn
  obtain ⟨hl,_,hF,_⟩ := view_law μ x J F ho hj hs hnf hf
  obtain ⟨_,hl₀,hG,hpair⟩ := view_law μ x J G ho hj hs hng hg
  have hif := (mi_view μ F hcn ho).trans_ne hi
  have hig := (mi_view μ G hcn ho).trans_ne hi
  obtain ⟨hi',hk,he⟩ := combine_charges μ hc hn hx hy hF hif
  obtain ⟨h₁,_,_⟩ := pair_chain μ hcn hx hy hF hif
  obtain ⟨_,hk₀,h₂⟩ := pair_chain μ hcn hx₀ hy₀ hG hig
  rw [flip_given μ _ hcn hx] at h₁
  have hc' : mi μ C (fun z => (X z,Y z)) = mi μ O C := mi_view μ F hc ho
  rw [hc'] at he hi'
  have h₃ : mi μ CN (fun z => (X z,Y z)) = mi μ CN (fun z => (X₀ z,Y₀ z)) :=
    (mi_view μ F hcn ho).trans (mi_view μ G hcn ho).symm
  rw [h₃,sideH_eq μ _ hcn hx] at he
  rw [sideH_eq μ _ hcn hx₀,hpair] at h₂
  exact ⟨hi',hk,hl,h₁,hl₀,hk₀,by linarith only [he,h₂]⟩

end Six.OutputSecond
