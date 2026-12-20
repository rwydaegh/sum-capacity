import Six.RealFlowBasic

/-! The flow uses an unnormalized Gaussian kernel. Restoring its
normalizing constant relates the flow entropy to the finite-word
convention used for the kept-block calculation. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters Letters.Entropy HeatBlocks Real

variable {ι κ E Ω : Type} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} (e : OrthonormalBasis κ ℝ E) (S : κ → ℝ)

local notation "γ" => stdGaussian E
local notation "M" => GaussianList.mass E 1

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] in
theorem density_eq (hx : Measurable X) (y : E) :
    Mixture.density (μ.map X) y = M * Smoothed.density μ X y := by
  have hm : Measurable (Mixture.kernel y) := by unfold Mixture.kernel; fun_prop
  rw [Mixture.density,integral_map hx.aemeasurable hm.aestronglyMeasurable,
    Smoothed.density,← integral_const_mul]
  have hM : M ≠ 0 := by unfold GaussianList.mass; positivity
  simp only [GaussianList.pdf, Mixture.kernel, mul_one, mul_div_cancel₀ _ hM]

theorem entropy_eq (hx : Measurable X) (hi : MemLp X 2 μ) :
    RealFlow.entropy μ X = -log M + Smoothed.entropy μ X := by
  have hd := Smoothed.measurable_density (μ := μ) hx
  have hp := Smoothed.density_pos (μ := μ) hx
  have hm : Measurable (fun z : Ω × E => X z.1 + z.2) :=
    (hx.comp measurable_fst).add measurable_snd
  have hj : Integrable (fun z : Ω × E => -log (Smoothed.density μ X (X z.1 + z.2)))
      (μ.prod γ) := by
    erw [← integrable_map_measure (g := fun z => -log (Smoothed.density μ X z))
      hd.log.neg.aestronglyMeasurable hm.aemeasurable, Smoothed.observation_law hx,
      integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hp _).le] using
      Smoothed.integrable_entropy hx hi.norm.integrable_sq
  have hM : M ≠ 0 := by unfold GaussianList.mass; positivity
  rw [RealFlow.entropy,Smoothed.entropy_eq hx]
  simp_rw [density_eq hx,log_mul hM (hp _).ne',neg_add]
  rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul]

theorem flow_normalize (hx : Measurable X) (hi : MemLp X 2 μ) :
    RealFlow.H e μ X S = 2 * Smoothed.entropy μ (inverseRoot e S ∘ X) +
      (∑ i, log (S i)) - Module.finrank ℝ E * log (2 * π) := by
  rw [RealFlow.H, entropy_eq ((inverseRoot e S).continuous.measurable.comp hx)
    (hi.continuousLinearMap_comp _), GaussianList.mass, mul_one, log_rpow (by positivity)]
  ring

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Law ι) (x : ι → E)

theorem finite_normalize :
    HeatBlocks.H e p x S = 2 * Smoothed.entropy p.dist (inverseRoot e S ∘ x) +
      (∑ i, log (S i)) - Module.finrank ℝ E * (1 + log (2 * π)) := by
  have he : Smoothed.density p.dist (inverseRoot e S ∘ x) =
      Entropy.pdf p (FineDiagonal.centers e x S) := by
    funext y
    change _ = ∑ i, atom p (FineDiagonal.centers e x S) i y
    simp only [GaussianBlock.atom_eq, Smoothed.density, Law.integral_dist, smul_eq_mul]
    rfl
  rw [HeatBlocks.H, Smoothed.entropy, he]
  rfl

end Six.EntranceReal.Stop
