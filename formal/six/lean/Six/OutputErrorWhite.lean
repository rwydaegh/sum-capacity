import Six.OutputSecondDirect
import Six.FineReading

/-! # The conditional entropy of a whitened observation

The physical observation and its side information need only have
the stated joint law. The pilot input may have continuous support.
The result includes finiteness of the conditional divergence.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real OutputSecond FineInformation Smoothed
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω Ξ B : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    {L : Ξ → B} {X : Ξ → Space n} {S : Ω → B} {Y : Ω → Space n}

local notation "γ" => stdGaussian (Space n)

theorem white_entropy (hs : Measurable S) (hy : Measurable Y)
    (hl : Measurable L) (hx : Measurable X) (hi : MemLp X 2 ρ)
    (h : μ.map (fun z => (Y z,S z)) =
      (ρ.prod γ).map (fun z => (X z.1+z.2,L z.1))) :
    conditionalKL μ Y S 1 ≠ ∞ ∧
    conditionalH μ Y S 1 = 2*entropyGiven ρ L X - n * (1+log (2*π)) := by
  let J := μ.map (fun z => (Y z,S z))
  have hm : Measurable (fun z : Ξ × Space n => X z.1+z.2) :=
    (hx.comp measurable_fst).add measurable_snd
  have hℓ : Measurable (fun z : Ξ × Space n => L z.1) := hl.comp measurable_fst
  have hn : normal n 1 = γ := by
    simp [normal,show (fun z : Space n => z) = id from rfl]
  have hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hy.prodMk hs).aemeasurable).mpr inferInstance
  have hμ : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hL : μ.map S = ρ.map L := by
    have hu := congrArg Measure.snd h
    rw [Measure.snd_map_prodMk hy hs,Measure.snd_map_prodMk hm hℓ] at hu
    change μ.map S = (ρ.prod γ).map (L ∘ Prod.fst) at hu
    rw [← Measure.map_map hl measurable_fst,Measure.map_fst_prod,measure_univ,one_smul] at hu
    exact hu
  have hX : J.fst = (ρ.prod γ).map (fun z => X z.1+z.2) := by
    unfold J
    rw [h,Measure.fst_map_prodMk hm hℓ]
  have he : (∫ z, ‖z‖^2 ∂J.fst) = ∫ z, ‖Y z‖^2 ∂μ := by
    unfold J
    rw [Measure.fst_map_prodMk hy hs,integral_map hy.aemeasurable (by fun_prop)]
  have hd := OutputDivergence.divergence hx hi.norm.integrable_sq one_pos
  dsimp only at hd
  rw [← hX,GaussianList.gaussian_one,he,show Module.finrank ℝ (Space n) = n from finrank_euclideanSpace_fin,
    mul_one,mul_one] at hd
  have hj : added ρ X L 1 = J := by rw [added,hn]; exact h.symm
  have hu := added_info ρ hx hl one_pos ((hi.const_smul (√1)⁻¹).norm.integrable_sq)
  rw [hj,← hL] at hu
  simp only [sqrt_one,inv_one,one_smul] at hu
  have hc : conditionalKL μ Y S 1 = klDiv J.fst γ + ListIndex.info J (μ.map S) := by
    rw [conditionalKL,hn]
    exact ListIndex.chain J γ (μ.map S)
  refine ⟨hc.trans_ne (ENNReal.add_ne_top.mpr ⟨hd.1,hu.1⟩),?_⟩
  rw [conditionalH,hc,ENNReal.toReal_add hd.1 hu.1,log_one]
  linarith only [hd.2,hu.2]

end Six.OutputError
