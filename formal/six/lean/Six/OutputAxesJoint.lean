import Six.OutputAxesCanonical
import Six.OutputAxesPosterior

/-! The two disclosures use the pilot tag and independent auxiliary
noises. The original letter still has the table posterior given this
larger experiment and the first high reading. -/

noncomputable section
namespace Six.OutputSecond.Canonical

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
  PilotCharge Comparison OutputError.Pilot
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n b : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (E : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b)
    (D ξ : ℝ)

local notation "A" => Space G.dimV
local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin G.dimK)))
local notation "B" => Space b
local notation "γ" => stdGaussian B
local notation "η" => stdGaussian A
local notation "σ" => stdGaussian U
local notation "ν" => tagLaw y k G s h.measurable_weight
local notation "K" => PilotSeed.postKernel s h.measurable_post
local notation "Ω" => State y G S b
local notation "μ" => sample y k G s h S b
local notation "T" => Side y G S b
local notation "Λ" => Tag y G
local notation "C" => data y k G s S E D ξ
local notation "L" => label y G S b
local notation "I" => letter y G S b
local notation "Z" => privateNoise y G S b
local notation "X" => first y k G S E
local notation "Y" => early y k G S E
local notation "τ" => (1-k.θ)
local notation "e" => EuclideanSpace.basisFun (Fin G.dimK) ℝ
local notation "P" => Measure.prod (Measure.prod (Measure.prod σ η) γ) γ

private theorem pieces (b : ℕ) :
    MeasurePreserving (fun z : State y G S b =>
      ((((label y G S b z,letter y G S b z),(((z.1.1.1.1.2,z.1.1.2),z.1.2),z.2))),
        privateNoise y G S b z))
      (sample y k G s h S b)
      ((((ν) ⊗ₘ K).prod ((((σ).prod η).prod (stdGaussian (Space b))).prod
        (stdGaussian (Space b)))).prod η) := by
  have hp : MeasurePreserving (fun z : SyncJoin.Source y G =>
      (MeanDegrade.tag y G z,z.2.2)) (SyncJoin.source y k G s h) ((ν) ⊗ₘ K) :=
    ⟨(MeanDegrade.tag_meas y G).prodMk measurable_snd.snd,MeanDegrade.joint y k G s h⟩
  have h₀ : MeasurePreserving (fun z : CleanState y G S =>
      (((cleanTag y G S z,z.1.1.2.2),z.1.2),z.2)) (cleanLaw y k G s h S)
      ((((ν) ⊗ₘ K).prod σ).prod η) :=
    (hp.prod (MeasurePreserving.id σ)).prod (MeasurePreserving.id η)
  have h₁ := posterior_extend h₀ η
  have h₂ := posterior_extend h₁ (stdGaussian (Space b))
  exact posterior_extend h₂ (stdGaussian (Space b))

theorem posterior :
    (μ).map (fun z => ((((C z,L z),X z),I z),Z z)) =
      (((μ).map (fun z => ((C z,L z),X z))) ⊗ₘ
        (K).comap (fun z => z.1.2) measurable_fst.snd).prod η := by
  let Ψ := Λ × ((U × A) × B) × B
  let f := fun z : Ψ => Y z.1 + √τ • z.2.1.2
  let g := fun z : Ψ =>
    (FrameLabel.project e Sᶜ (√k.θ • z.1.1) + √τ • z.2.1.1.1,
      f z + √D • z.2.2,(√(1+ξ/4))⁻¹ • tagMean y k G s z.1 + z.2.1.1.2)
  have hf : Measurable f := ((early_meas y k G S E).comp measurable_fst).add
    (measurable_snd.fst.snd.const_smul (√τ))
  have hg : Measurable g :=
    (((FrameLabel.project e Sᶜ).continuous_of_finiteDimensional.measurable.comp
      (measurable_fst.fst.const_smul (√k.θ))).add
        (measurable_snd.fst.fst.fst.const_smul (√τ))).prodMk
      ((hf.add (measurable_snd.snd.const_smul (√D))).prodMk
        ((((tagMean_meas y k G s h).comp measurable_fst).const_smul (√(1+ξ/4))⁻¹).add
          measurable_snd.fst.fst.snd))
  exact coupled_posterior μ ν P η K («L» := L) («J» := I) («R» := fun z : Ω => (((z.1.1.1.1.2,z.1.1.2),z.1.2),z.2)) («Z» := Z)
    hg hf (pieces y k G s h S b)

end Six.OutputSecond.Canonical
