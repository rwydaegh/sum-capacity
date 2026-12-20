import Six.EntranceRealSupport

/-! # A quadratic entropy support on any probability space

The two Gaussian translates are evaluated using the same independent
standard noise. Their relative displacement can depend on the input.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real EntranceReal
open scoped ENNReal RealInnerProductSpace

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → E}

local notation "γ" => stdGaussian E
local notation "c₀" => (GaussianList.mass E 1)⁻¹

theorem log_integrable (hX : Measurable X) (hi : MemLp X 2 μ) :
    Integrable (fun w => -log (Smoothed.density μ X (X w.1+w.2))) (μ.prod γ) := by
  let G (y) := -log (Smoothed.density μ X y)
  have hg : Measurable G := (Smoothed.measurable_density hX).log.neg
  have hm : Measurable (fun z : Ω × E => X z.1 + z.2) :=
    (hX.comp measurable_fst).add measurable_snd
  apply (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp
  rw [Smoothed.observation_law hX,integrable_withDensity_iff_integrable_smul'
    (Smoothed.measurable_density hX).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (Smoothed.density_pos hX _).le,G] using
    Smoothed.integrable_entropy hX hi.norm.integrable_sq

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem smoothed_eq (hX : Measurable X) (y : E) :
    Smoothed.density μ X y = c₀ * Mixture.density (μ.map X) y := by
  have h : Measurable (Mixture.kernel y) := by unfold Mixture.kernel; fun_prop
  rw [Smoothed.density,Mixture.density,integral_map hX.aemeasurable h.aestronglyMeasurable,
    ← integral_const_mul]
  simp only [GaussianList.pdf,Mixture.kernel,mul_one,div_eq_inv_mul]

theorem support (hX : Measurable X) (hY : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ)
    (hs : MemLp (fun w : Ω × E => Mixture.score (μ.map X) (X w.1+w.2)) 2 (μ.prod γ)) :
    2*Smoothed.entropy μ Y - 2*Smoothed.entropy μ X ≤
      2 * (∫ w, ⟪Mixture.score (μ.map X) (X w.1+w.2), Y w.1-X w.1⟫ ∂μ.prod γ) +
        ∫ w, ‖Y w.1-X w.1‖^2 ∂μ.prod γ := by
  have h₁ : HasLaw (fun w : Ω × E => Y w.1+w.2)
      (volume.withDensity (fun y => ENNReal.ofReal (Smoothed.density μ Y y))) (μ.prod γ) :=
    ⟨((hY.comp measurable_fst).add measurable_snd).aemeasurable,Smoothed.observation_law hY⟩
  have h₂ : HasLaw (fun w : Ω × E => X w.1+w.2)
      (volume.withDensity (fun y => ENNReal.ofReal (Smoothed.density μ X y))) (μ.prod γ) :=
    ⟨((hX.comp measurable_fst).add measurable_snd).aemeasurable,Smoothed.observation_law hX⟩
  have hd : MemLp (fun z : Ω × E => Y z.1-X z.1) 2 (μ.prod γ) := (hj.sub hi).comp_fst γ
  have hp := Heat.pair_int hs hd
  have hq := hd.norm.integrable_sq
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  have h := entropy_compare (Smoothed.measurable_density hY) (Smoothed.density_pos hY) h₁
    (Smoothed.measurable_density hX) (Smoothed.density_pos hX) h₂
    (log_integrable μ hY hj) (log_integrable μ hX hi) (hp.fun_add (hq.div_const 2))
    (by
      refine ae_of_all _ fun w => ?_
      have hc : 0 < c₀ := by unfold GaussianList.mass; positivity
      have hh := Mixture.tangent (μ.map X) (X w.1+w.2) (Y w.1-X w.1)
      rw [show X w.1+w.2+(Y w.1-X w.1) = Y w.1+w.2 by abel] at hh
      rw [smoothed_eq μ hX,smoothed_eq μ hX,
        log_mul hc.ne' (Mixture.positive _ _).ne',log_mul hc.ne' (Mixture.positive _ _).ne']
      linarith only [hh])
  rw [integral_add hp (hq.div_const 2),integral_div] at h
  rw [Smoothed.entropy_eq hY,Smoothed.entropy_eq hX]
  linarith only [h]

end Six.OutputError
