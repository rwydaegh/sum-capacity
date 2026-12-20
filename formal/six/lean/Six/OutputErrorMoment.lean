import Six.OutputErrorWhite
import Six.OutputErrorReference
import Six.OutputFiniteTranslate

/-! # The physical divergence of a noisy labelled pilot

The loss used in the Fisher estimates differs from twice the physical
relative entropy by a constant depending only on the dimension.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real OutputSecond Smoothed
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → U} {X : Ω → Space n} {t p : ℝ}

local notation "γ" => stdGaussian (Space n)
local notation "π₀" => μ.prod γ

theorem sample_moment (hi : MemLp X 2 μ) (ht : 0 < t) :
    (∫ z, ‖X z.1 + √t • z.2‖^2 ∂π₀) = (∫ z, ‖X z‖^2 ∂μ) + n*t := by
  let G (z : Space n) := √t • z
  have hj : MemLp G 2 γ := IsGaussian.memLp_two_id.const_smul (√t)
  have hc : Integrable (fun z => ⟪X z.1,G z.2⟫) π₀ :=
    (hi.integrable (by norm_num)).op_fst_snd (by fun_prop) ⟨1, fun x y => by
      simpa only [one_mul] using norm_inner_le_norm (𝕜 := ℝ) x y⟩ (hj.integrable (by norm_num))
  have he : (∫ z, ⟪X z.1,G z.2⟫ ∂π₀) = ⟪∫ z, X z ∂μ, ∫ z, G z ∂γ⟫ :=
    integral_prod_bilin (innerSL ℝ) (hi.integrable (by norm_num)) (hj.integrable (by norm_num))
  have hz : (∫ z, G z ∂γ) = 0 := by
    change (∫ z, √t • id z ∂γ) = 0
    rw [integral_smul]
    simp only [id_eq,integral_id_stdGaussian,smul_zero]
  have hg : (∫ z, ‖G z‖^2 ∂γ) = n*t := by
    simp only [G,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt ht.le,integral_const_mul,
      MarkFisher.second,Space,finrank_euclideanSpace_fin,mul_comm]
  change (∫ z, ‖X z.1 + G z.2‖^2 ∂π₀) = _
  simp_rw [norm_add_sq_real]
  rw [integral_add ((hi.norm.integrable_sq.comp_fst γ).fun_add (hc.const_mul 2))
      (hj.norm.integrable_sq.comp_snd μ),integral_add (hi.norm.integrable_sq.comp_fst γ)
      (hc.const_mul 2),integral_const_mul,he,hz,inner_zero_right,mul_zero,add_zero,
    integral_fun_fst (fun z => ‖X z‖^2),integral_fun_snd (fun z => ‖G z‖^2),hg,
    probReal_univ,probReal_univ,one_smul,one_smul]

variable [StandardBorelSpace U] [Nonempty U]

set_option maxHeartbeats 600000 in
theorem pilot_divergence (hl : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ)
    (ht : 0 < t) (hp : 0 < p+t) :
    afterKL μ X L p t ≠ ∞ ∧
    2*(afterKL μ X L p t).toReal =
      referenceTerms p (∫ z, ‖z‖^2 ∂γ) (∫ z, ‖X z‖^2 ∂μ) t -
        2*entropyGiven μ L (fun z => inverseDev t • X z) + n*log (2*π) := by
  let B (z : Ω × Space n) := L z.1
  let H (z : Ω × Space n) := inverseDev t • X z.1 + z.2
  let Y (z : Ω × Space n) := X z.1 + √t • z.2
  have hb : Measurable B := hl.comp measurable_fst
  have hh : Measurable H := ((hx.comp measurable_fst).const_smul (inverseDev t)).add measurable_snd
  have hy : Measurable Y := (hx.comp measurable_fst).add (measurable_snd.const_smul (√t))
  have hZ : MemLp (fun z : Ω × Space n => z.2) 2 π₀ := IsGaussian.memLp_two_id.comp_snd μ
  have hY : MemLp Y 2 π₀ := (hi.comp_fst γ).add (hZ.const_smul (√t))
  have hm : MeasurePreserving (fun z : Ω × Space n => (z.1,√t • z.2)) π₀ (μ.prod (normal n t)) :=
    (MeasurePreserving.id μ).prod
      (show MeasurePreserving (fun z => √t • z) γ (normal n t) from
        ⟨measurable_id.const_smul (√t),rfl⟩)
  have hj : afterKL μ X L p t = conditionalKL π₀ Y B (p+t) := by
    have hu : (π₀).map B = μ.map L := by
      change (π₀).map (L ∘ Prod.fst) = _
      rw [← Measure.map_map hl measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    rw [afterKL,conditionalKL,hu,HeatShift.observation,← hm.map_eq]
    erw [Measure.map_map (((hx.comp measurable_fst).add measurable_snd).prodMk hb) hm.measurable]
    rfl
  have he := white_entropy π₀ μ hb hh hl (X := fun z => inverseDev t • X z)
    (hx.const_smul (inverseDev t)) (hi.const_smul (inverseDev t)) rfl
  have hr := sqrt_pos.mpr ht
  have hf := conditionalKL_scale (μ := π₀) hr.ne' one_pos hb hh
  have hu := conditionalH_scale (μ := π₀) hr.ne' one_pos hb hh
  have h₀ : (fun z => √t • H z) = Y := by
    funext z
    simp only [H,Y,inverseDev,smul_add,smul_inv_smul₀ hr.ne']
  rw [h₀,sq_sqrt ht.le,mul_one] at hu hf
  have h₂ : conditionalKL π₀ Y B t ≠ ∞ := hf.trans_ne he.1
  have hd : MemLp ((fun _ : U => (0 : Space n)) ∘ B) 2 π₀ := memLp_const _
  have h₃ := conditionalH_translate hp ht hb hy measurable_const hY hd h₂
  have h₄ := conditionalKL_translate_finite hp ht hb hy measurable_const hY hd h₂
  simp only [add_zero] at h₃ h₄
  rw [hj]
  refine ⟨h₄,?_⟩
  rw [hu,he.2,conditionalH] at h₃
  have hm' : (∫ z, ‖Y z‖^2 ∂π₀) = (∫ z, ‖X z‖^2 ∂μ) + n*t := sample_moment μ hi ht
  rw [hm'] at h₃
  rw [referenceTerms,MarkFisher.second,show Module.finrank ℝ (Space n) = n from
    finrank_euclideanSpace_fin]
  linarith only [h₃]

end Six.OutputError.Gaussian
