import Six.OutputErrorWhite
import Six.OutputSecondLabel
import Six.OutputFiniteTranslate

/-! # The cost of conditioning on a fresh Gaussian mean reading

For an arbitrary state and an arbitrary retained observation, charge
the reduction in entropy to the conditional information of the tag.
The tag determines the mean that enters the Gaussian reading.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real OutputSecond FineInformation Smoothed
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [StandardBorelSpace U] [Nonempty U] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → U} {X : Ω → Space n} {w : ℝ}

local notation "γ" => stdGaussian (Space n)
local notation "P" => μ.prod (normal n w)

theorem side_read (hl : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ) (hw : 0 < w) :
    sideH P (L ∘ Prod.fst) (fun z => X z.1+z.2) w =
      2 * entropyGiven μ L (fun z => (√w)⁻¹ • X z) -
        n*(1+log (2*π)) - n * log ((√w)⁻¹^2) := by
  let f (z : Ω × Space n) := (z.1,√w • z.2)
  have hf : MeasurePreserving f (μ.prod γ) P :=
    (MeasurePreserving.id μ).prod
      (show MeasurePreserving (fun z => √w • z) γ (normal n w) from
        ⟨measurable_id.const_smul (√w),rfl⟩)
  let Y (z : Ω × Space n) := X z.1+z.2
  have hm : Measurable Y := (hx.comp measurable_fst).add measurable_snd
  have hz : Measurable (fun z => (√w)⁻¹ • Y z) := hm.const_smul (√w)⁻¹
  have hs : Measurable (L ∘ Prod.fst : Ω × Space n → U) := hl.comp measurable_fst
  have hr := sqrt_pos.mpr hw
  have hj : (P).map (fun z => ((√w)⁻¹ • Y z,L z.1)) =
      (μ.prod γ).map (fun z => ((√w)⁻¹ • X z.1+z.2,L z.1)) := by
    refine (congrArg (Measure.map _) hf.map_eq.symm).trans ?_
    erw [Measure.map_map (hz.prodMk hs) hf.measurable]
    simp only [Function.comp_def,Y,f,smul_add,inv_smul_smul₀ hr.ne']
  have he := (white_entropy P μ hs hz hl (X := fun z => (√w)⁻¹ • X z)
    (hx.const_smul (√w)⁻¹) (hi.const_smul (√w)⁻¹) hj).2
  have hu := conditionalH_scale (μ := P) (inv_ne_zero hr.ne') hw hs hm
  rw [inv_pow,sq_sqrt hw.le,inv_mul_cancel₀ hw.ne'] at hu
  rw [inv_pow,sq_sqrt hw.le]
  have hq : sideH P (L ∘ Prod.fst) Y w = conditionalH P Y (L ∘ Prod.fst) w := by
    rw [sideH,conditionalH,conditionalKL,flip_given P (normal n w) hs hm]
  change sideH P (L ∘ Prod.fst) Y w = _
  rw [hq]
  linarith only [hu,he]

variable [StandardBorelSpace V] [Nonempty V] {T : Ω → V} {G : V → Space n}

theorem fresh_bound (hl : Measurable L) (ht : Measurable T) (hg : Measurable G)
    (hi : MemLp (G ∘ T) 2 μ) (hw : 0 < w)
    (hf : HeatShift.conditionalInfo P (L ∘ Prod.fst)
      (fun z => G (T z.1) + z.2) (T ∘ Prod.fst) ≠ ∞) :
    2 * (entropyGiven μ L (fun z => (√w)⁻¹ • G (T z)) -
      entropy (Measure.dirac (0 : Space n)) id) ≤
      2 * (HeatShift.conditionalInfo P (L ∘ Prod.fst)
        (fun z => G (T z.1) + z.2) (T ∘ Prod.fst)).toReal := by
  have hX := hg.comp ht
  have hy : Measurable (fun z : Ω × Space n => G (T z.1) + z.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have hc := label_charge P w (hl.comp measurable_fst) hy (ht.comp measurable_fst) hf le_rfl
  have hL : Measurable (fun z => (L z,T z)) := hl.prodMk ht
  have h₀ := entropyGiven_translate (μ := μ) hL (measurable_const (a := (0 : Space n)))
    ((hg.comp (measurable_snd (α := U))).const_smul (√w)⁻¹)
  simp only [Function.comp_apply,Pi.smul_apply,zero_add] at h₀
  rw [entropyGiven_zero μ hL] at h₀
  have ha := side_read μ hl (X := fun z => G (T z)) hX hi hw
  have hb := side_read μ hL (X := fun z => G (T z)) hX hi hw
  change sideH P (L ∘ Prod.fst) (fun z => G (T z.1)+z.2) w ≤
    sideH P ((fun z => (L z,T z)) ∘ Prod.fst) (fun z => G (T z.1)+z.2) w + _ at hc
  rw [ha,hb,h₀] at hc
  linarith only [hc]

end Six.OutputError.Gaussian
