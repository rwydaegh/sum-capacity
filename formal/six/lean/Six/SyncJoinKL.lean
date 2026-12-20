import Six.SyncDecouple
import Six.LowDisintegrate
import Letters.LabelBalance

/-! The reference cost of a noisy vector with an arbitrary input law.
The unit-noise calculation accepts different reference variances on
every axis, including axes where the reference is the noise itself. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  HeatBlocks Real Finset
open scoped ENNReal RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {X : Ω → Space n}

abbrev basis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

def law (μ : Measure Ω) (X : Ω → Space n) :=
  (μ.prod (stdGaussian (Space n))).map (fun p => X p.1 + p.2)

def H (μ : Measure Ω) (X : Ω → Space n) :=
  2 * Smoothed.entropy μ X - n * (1 + log (2 * π))

def moment (μ : Measure Ω) (X : Ω → Space n) (i : Fin n) :=
  ∫ ω, (X ω i)^2 ∂μ

def price (b u : ℝ) := log b + (u+1)/b - 1

theorem law_prob (hm : Measurable X) : IsProbabilityMeasure (law μ X) :=
  (Measure.isProbabilityMeasure_map_iff
    ((hm.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance

set_option maxHeartbeats 600000 in
theorem axis_second (hm : Measurable X) (hi : MemLp X 2 μ) (i : Fin n) :
    Integrable (fun y => (y i)^2) (law μ X) ∧
    (∫ y, (y i)^2 ∂law μ X) = moment μ X i + 1 := by
  let G := stdGaussian (Space n)
  have ha : Measurable (fun p : Ω × Space n => X p.1 + p.2) :=
    (hm.comp measurable_fst).add measurable_snd
  have hb : Measurable (fun y : Space n => (y i)^2) := by fun_prop
  have hx : MemLp (fun p : Ω × Space n => X p.1 + p.2) 2 (μ.prod G) :=
    (hi.comp_measurePreserving measurePreserving_fst).add
      ((IsGaussian.memLp_two_id (μ := G)).comp_measurePreserving measurePreserving_snd)
  have hy : Integrable (fun p : Ω × Space n => ((X p.1 + p.2) i)^2) (μ.prod G) :=
    (hx.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)).integrable_sq
  have hz : MemLp (fun z : Space n => z i) 2 G :=
    (IsGaussian.memLp_two_id (μ := G)).continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
  have h₀ : (∫ z, z i ∂G) = 0 := by
    simpa only [EuclideanSpace.basisFun_inner] using noise_mean (basis n) i
  have h₁ : (∫ z, (z i)^2 ∂G) = 1 := by
    simpa only [EuclideanSpace.basisFun_inner] using noise_second (basis n) i
  have hor (x : Space n) : (∫ z, ((x+z) i)^2 ∂G) = (x i)^2+1 := by
    simp only [PiLp.add_apply, add_sq]
    have hu := (hz.integrable (by norm_num)).const_mul (2*x i)
    rw [integral_add ((integrable_const _).fun_add hu) hz.integrable_sq,
      integral_add (integrable_const _) hu, integral_const, probReal_univ, one_smul,
      integral_const_mul, h₀, mul_zero, add_zero, h₁]
  refine ⟨(integrable_map_measure hb.aestronglyMeasurable ha.aemeasurable).mpr hy, ?_⟩
  rw [law, integral_map ha.aemeasurable hb.aestronglyMeasurable, integral_prod _ hy]
  change (∫ ω, ∫ z, ((X ω + z) i)^2 ∂G ∂μ) = _
  simp_rw [hor]
  have hxi : Integrable (fun ω => (X ω i)^2) μ := (hi.continuousLinearMap_comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)).integrable_sq
  rw [integral_add hxi
    (integrable_const _), integral_const, probReal_univ, one_smul]
  rfl

theorem diagonal_kl (hm : Measurable X) (hi : MemLp X 2 μ)
    {B : Fin n → ℝ} (hb : ∀ i, 0 < B i) :
    klDiv (law μ X) (gaussian (basis n) B) ≠ ∞ ∧
    2 * (klDiv (law μ X) (gaussian (basis n) B)).toReal =
      (∑ i, price (B i) (moment μ X i)) - H μ X := by
  let e := basis n
  let J := law μ X
  have : IsProbabilityMeasure J := law_prob hm
  have hJ : J = volume.withDensity (fun y => ENNReal.ofReal (Smoothed.density μ X y)) :=
    Smoothed.observation_law hm
  have hd := Smoothed.measurable_density (μ := μ) hm
  have hp := Smoothed.density_pos (μ := μ) hm
  have hl : Integrable (fun y => -log (Smoothed.density μ X y)) J := by
    rw [hJ, integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hp _).le] using
      Smoothed.integrable_entropy hm ((memLp_two_iff_integrable_sq_norm
        hm.aestronglyMeasurable).mp hi)
  have hl' : (∫ y, -log (Smoothed.density μ X y) ∂J) = Smoothed.entropy μ X := by
    rw [hJ, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp _).le, Smoothed.entropy]
  have hg : Measurable (gaussianPdf e B) :=
    (continuous_const.mul ((GaussianList.continuous_pdf 1).comp
      (inverseRoot e B).continuous)).measurable
  have hg' (y) : 0 < gaussianPdf e B y := mul_pos
    (inv_pos.mpr (prod_pos fun i _ => sqrt_pos.mpr (hb i))) (GaussianList.pdf_pos one_pos _)
  have ha (i : Fin n) : Integrable (fun y => log (B i) + (y i)^2 / B i) J :=
    (integrable_const _).add ((axis_second hm hi i).1.div_const _)
  have hu := integrable_finsetSum univ (fun i _ => ha i)
  have hc : Integrable (fun y => -log (gaussianPdf e B y)) J ∧
      (∫ y, -log (gaussianPdf e B y) ∂J) =
      ((n : ℝ)*log (2*π) + ∑ i, (log (B i)+(moment μ X i+1)/B i))/2 := by
    simp only [gaussian_loss e B hb, e, basis, EuclideanSpace.basisFun_inner,
      Space, finrank_euclideanSpace_fin]
    refine ⟨((integrable_const _).add hu).div_const _, ?_⟩
    rw [integral_div, integral_add (integrable_const _) hu, integral_finsetSum _ (fun i _ => ha i),
      integral_const, probReal_univ, one_smul]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    unfold J
    rw [integral_add (integrable_const _) ((axis_second hm hi i).1.div_const _),
      integral_div, integral_const, probReal_univ, one_smul, (axis_second hm hi i).2]
  obtain ⟨hf, he⟩ := Smoothed.kl_of_densities hd hg hp hg' hJ (gaussian_density e B hb) hl hc.1
  refine ⟨hf, ?_⟩
  change 2 * (klDiv J (gaussian e B)).toReal = _
  rw [he, hc.2, hl']
  simp only [H, price, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Six.SyncJoin
