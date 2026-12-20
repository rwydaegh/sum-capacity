import Six.MeanDegradeInitial
import Six.RealStopVolume
import Six.HotAugment

/-! Identification of the endpoint reading law. The high block
already contains one independent increment of variance d. The last
increment in the comparison brings this variance to 2d. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge HeatBlocks EntranceReal.Stop
open scoped ENNReal

theorem prepend {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (η : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    MeasurePreserving (fun z => (z.1.1,z.2,z.1.2)) ((μ.prod ν).prod η) (μ.prod (η.prod ν)) :=
  ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc μ ν η)

variable {n l r : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (b : Heats)
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Measure Λ} [IsProbabilityMeasure η]
    {A : Ω → Space (count d w i)} {L : Ω → Space l} {Y N : Ω → Space r}

local notation "a" => count d w i
local notation "G" => normal r b.d
local notation "K" => normal r (2*b.d)
local notation "U" => normal a v.g
local notation "F" => normal l (v.g*(1-k.θ))
local notation "C" => (fun z => ((A z,L z),Y z))

theorem stop_initial {ρ : Measure (HotAugment.Z (count d w i) l r)}
    [IsProbabilityMeasure ρ]
    (hp : MeasurePreserving (fun z => (C z,N z)) μ (ρ.prod G)) :
    initialLaw d w i k v b μ A L (Y+N) =
      (HotAugment.add ρ v.g (v.g*(1-k.θ)) (2*b.d)).map MeasurableEquiv.prodAssoc := by
  have hd : 0 < b.d := mul_pos (exp_pos _) b.η_pos
  have hh := HotAugment.normal_add r hd.le hd.le
  rw [← two_mul] at hh
  have h₁ := ((MeasurePreserving.id ρ).prod hh).comp
    ((measurePreserving_prodAssoc ρ G G).comp (hp.prod (MeasurePreserving.id G)))
  have h₂ := (prepend ρ K F).comp (h₁.prod (MeasurePreserving.id F))
  have h₃ := (prepend ρ ((F).prod K) U).comp (h₂.prod (MeasurePreserving.id U))
  have h₄ := ((MeasurePreserving.id ρ).prod
    ((measurePreserving_prodAssoc U F K).symm MeasurableEquiv.prodAssoc)).comp h₃
  have hm : Measurable (fun z : HotAugment.Z a l r × HotAugment.Z a l r => z.1 + z.2) :=
    measurable_fst.add measurable_snd
  rw [HotAugment.add,HotAugment.ν,← h₄.map_eq,Measure.map_map hm h₄.measurable,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable (hm.comp h₄.measurable)]
  unfold initialLaw extend
  congr 1
  funext z
  exact Prod.ext rfl (Prod.ext rfl (add_assoc _ _ _))

variable {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (Space n)) (S : κ → ℝ)
    (σ : Space n ≃ᵐ (Space (count d w i) × Space l) × Space r)
    {X : Λ → Space n}

theorem scaled_stop (hx : Measurable X)
    (ha : ∀ x y, σ (x+y) = σ x + σ y)
    (hσ : MeasurePreserving σ (gaussian e S)
      (HotAugment.ν v.g (v.g*(1-k.θ)) (2*b.d)))
    (hp : MeasurePreserving (fun z => (C z,N z)) μ ((η.map (σ ∘ X)).prod G)) :
    ((readingLaw e S η X).map σ).map MeasurableEquiv.prodAssoc =
      initialLaw d w i k v b μ A L (Y+N) := by
  have hc := σ.measurable.comp hx
  let : IsProbabilityMeasure (η.map (σ ∘ X)) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have hg : MeasurePreserving (rootMap e S) (stdGaussian (Space n)) (gaussian e S) :=
    ⟨(rootMap e S).continuous.measurable,rfl⟩
  have he := (hc.measurePreserving η).prod (hσ.comp hg)
  have hm : Measurable (fun z : Λ × Space n => X z.1 + rootMap e S z.2) :=
    (hx.comp measurable_fst).add (hg.measurable.comp measurable_snd)
  rw [stop_initial d w i k v b hp,readingLaw,Measure.map_map σ.measurable hm,
    HotAugment.add,← he.map_eq,Measure.map_map (by fun_prop) he.measurable]
  congr 2
  funext z
  exact ha _ _

end Six.MeanDegrade
