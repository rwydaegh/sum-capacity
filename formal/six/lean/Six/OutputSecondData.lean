import Six.OutputSecondDraw
import Six.OutputSecondRefresh

/-! Generate the direct pilot and the label from the finite posterior
table. The normalized joint pilot is changed back to receiver units
before splitting it, so there is no entropy correction for a change
of auxiliary coordinates. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel GaussianInputs FrameLabel PilotCharge Comparison
  MeasureTheory ProbabilityTheory InformationTheory HeatShift Real
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    (hw : Measurable (fun y => (s y).weight.prob)) (hp : Measurable (fun y a => ((s y).post a).prob))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis κ ℝ (Space d.dimK)) (A : Finset κ)
    (hθ : 0 < k.θ)

local notation "l" => Fintype.card (Aᶜ : Finset κ)
local notation "m" => Fintype.card A

def rescale (r : ℕ) {t : ℝ} (ht : 0 < t) : Space r ≃ᵐ Space r :=
  ⟨⟨fun z => √t • z, fun z => (√t)⁻¹ • z,
    fun z => inv_smul_smul₀ (sqrt_pos.mpr ht).ne' z,
    fun z => smul_inv_smul₀ (sqrt_pos.mpr ht).ne' z⟩,
    measurable_id.const_smul _,measurable_id.const_smul _⟩

def pilotOrder (hθ : 0 < k.θ) : Space d.dimK ≃ᵐ Space l × Space m :=
  (LowAxes.split e A).trans ((rescale l hθ).prodCongr (rescale m hθ))

local notation "E" => pilotOrder x k d e A hθ
local notation "V" => (fun i => d.part (x.X i))
local notation "L" => (fun i => project e Aᶜ (d.pilot (x.X i)))
local notation "X" => (fun i => project e A (d.pilot (x.X i)))
local notation "ν" => Measure.prod x.p.dist (normal l k.θ)
local notation "ρ" => tableLaw x k d s hw hp

theorem pilotOrder_normal :
    MeasurePreserving E (stdGaussian (Space d.dimK))
      ((normal l k.θ).prod (normal m k.θ)) := by
  have hn (r : ℕ) : MeasurePreserving (rescale r hθ) (stdGaussian (Space r)) (normal r k.θ) :=
    ⟨(rescale r hθ).measurable,rfl⟩
  exact ((hn l).prod (hn m)).comp (LowAxes.standard e A)

theorem pilotOrder_center (i : x.I) (z : Space d.dimK) :
    (E) (centers x k d i + z) = (L i + ((E) z).1,X i + ((E) z).2) := by
  let c := d.pilot (x.X i)
  change (√k.θ • project e Aᶜ ((√k.θ)⁻¹ • c + z),√k.θ • project e A ((√k.θ)⁻¹ • c + z)) =
    (project e Aᶜ c + √k.θ • project e Aᶜ z,project e A c + √k.θ • project e A z)
  simp only [map_add,map_smul,smul_add,smul_inv_smul₀ (sqrt_pos.mpr hθ).ne']

theorem data_sample :
    MeasurePreserving (fun z : Direct x d => ((E) z.1.1,d.symbol z.2)) ρ
      (pilotData ν (fun z => L z.1 + z.2) (X ∘ Prod.fst) (V ∘ Prod.fst) k.θ) := by
  have hn := pilotOrder_normal x k d e A hθ
  have hs := pilotOrder_center x k d e A hθ
  exact split_sample x k d s hw hp E L X hn hs

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {C : Ω → U} {O : Ω → Space d.dimV}

theorem fresh_table (a q : ℝ) (hc : Measurable C) (ho : Measurable O)
    (hinfo : conditionalInfo ρ (fun z => (E) z.1.1) (fun z => d.symbol z.2)
      (fun z => z.1.2) = ENNReal.ofReal ((∫ y, inputInfo x k d s y ∂law x k d)/2)) :
    freshH ((μ).prod ν) (fun z => L z.2.1 + z.2.2) (C ∘ Prod.fst)
      (fun z => X z.2.1) (fun z => V z.2.1 + a • O z.1) k.θ q ≤
      sideH ((ρ).prod μ) (fun z => (((E) z.1.1.1,C z.2),z.1.1.2))
        (fun z => d.symbol z.1.2 + a • O z.2) q + ∫ y, inputInfo x k d s y ∂law x k d := by
  have hl : Measurable (fun z : x.I × Space l => L z.1 + z.2) :=
    ((measurable_of_finite L).comp measurable_fst).add measurable_snd
  have hx : Measurable (X ∘ (@Prod.fst x.I (Space l))) := (measurable_of_finite X).comp measurable_fst
  have hv : Measurable (V ∘ (@Prod.fst x.I (Space l))) := (measurable_of_finite V).comp measurable_fst
  have hk : Measurable (fun z : Direct x d => (E) z.1.1) := (E).measurable.comp measurable_fst.fst
  have hb : Measurable (fun z : Direct x d => d.symbol z.2) :=
    (measurable_of_finite d.symbol).comp measurable_snd
  have hn : Measurable (fun z : Direct x d => z.1.2) := measurable_fst.snd
  have hi : 0 ≤ ∫ y, inputInfo x k d s y ∂law x k d :=
    integral_nonneg fun y => ((s y).outputInfo_nonneg d.symbol).trans
      ((s y).outputInfo_le_inputInfo d.symbol)
  have he := refresh_label μ ν ρ a q hc ho hl hx hv hk hb hn
    (data_sample x k d s hw hp e A hθ) (hinfo.trans_ne ENNReal.ofReal_ne_top)
  have hhalf (z : ℝ) : 2 * (z/2) = z := by ring
  rw [hinfo,ENNReal.toReal_ofReal (div_nonneg hi zero_le_two),hhalf] at he
  exact he

end Six.OutputSecond
