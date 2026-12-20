import Six.HeatShift

/-! A side-dependent translation of Gaussian noise preserves finite
relative entropy when the noise and translated reading have second
moments. The side law may be arbitrary. -/

noncomputable section
namespace Six.OutputFinite

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

theorem llr_density {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure A) [SigmaFinite ρ]
    {f : A → ℝ} (hf : Measurable f) (hp : ∀ x, 0 < f x) (ha : μ ≪ ρ) :
    llr μ (ρ.withDensity (fun x => ENNReal.ofReal (f x))) =ᵐ[μ]
      fun x => -log (f x) + llr μ ρ x := by
  have hn : ∀ᵐ x ∂ρ, ENNReal.ofReal (f x) ≠ 0 :=
    ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne'
  filter_upwards [ha.ae_le (Measure.rnDeriv_withDensity_right μ ρ
    hf.ennreal_ofReal.aemeasurable hn (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)),
    Measure.rnDeriv_pos ha,ha.ae_le (Measure.rnDeriv_lt_top μ ρ)] with x hx hx₁ hx₂
  rw [llr_def,llr_def]
  simp only [hx,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (hp x).le,
    log_mul (inv_ne_zero (hp x).ne') (ENNReal.toReal_pos hx₁.ne' hx₂.ne).ne',log_inv]

private theorem finite_density {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure A) [SigmaFinite ρ]
    {f : A → ℝ} (hf : Measurable f) (hp : ∀ x, 0 < f x)
    (hi : Integrable (fun x => log (f x)) μ) :
    klDiv μ (ρ.withDensity (fun x => ENNReal.ofReal (f x))) ≠ ∞ ↔
      μ ≪ ρ ∧ Integrable (llr μ ρ) μ := by
  have hn : ∀ᵐ x ∂ρ, ENNReal.ofReal (f x) ≠ 0 :=
    ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne'
  have he := llr_density μ ρ hf hp
  rw [klDiv_ne_top_iff]
  constructor
  · rintro ⟨ha,hb⟩
    have hc := ha.trans (withDensity_absolutelyContinuous _ _)
    refine ⟨hc,((hb.congr (he hc)).sub hi.neg).congr ?_⟩
    filter_upwards with x
    exact add_sub_cancel_left _ _
  · rintro ⟨ha,hb⟩
    exact ⟨ha.trans (withDensity_absolutelyContinuous' hf.ennreal_ofReal.aemeasurable hn),
      (hi.neg.add hb).congr (he ha).symm⟩

theorem finite_pdf {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure A) [SigmaFinite ρ]
    {n : ℕ} {Y : A → Space n} {v : ℝ} (hv : 0 < v) (hy : Measurable Y)
    (hi : Integrable (fun z => ‖Y z‖^2) μ) :
    klDiv μ (ρ.withDensity (fun z => ENNReal.ofReal (GaussianList.pdf v (Y z)))) ≠ ∞ ↔
      μ ≪ ρ ∧ Integrable (llr μ ρ) μ := by
  refine finite_density μ ρ ((GaussianList.continuous_pdf v).measurable.comp hy)
    (fun z => GaussianList.pdf_pos hv (Y z)) ?_
  have hm : GaussianList.mass (Space n) v ≠ 0 := by unfold GaussianList.mass; positivity
  simp only [GaussianList.pdf,log_div (exp_pos _).ne' hm,log_exp]
  exact (hi.neg.div_const _).sub (integrable_const _)

variable {A : Type} [MeasurableSpace A] {n : ℕ} (ρ : Measure A) [IsProbabilityMeasure ρ]
    {D : A → Space n} {g p : ℝ}

omit [IsProbabilityMeasure ρ] in
theorem product_density (hg : 0 < g) :
    ρ.prod (normal n g) = (ρ.prod (volume : Measure (Space n))).withDensity
      (fun z => ENNReal.ofReal (GaussianList.pdf g z.2)) := by
  rw [normal,← GaussianList.gaussian_eq_map _ hg,GaussianList.gaussian,Empirical.output]
  exact prod_withDensity_right (GaussianList.continuous_pdf g).measurable.ennreal_ofReal

omit [IsProbabilityMeasure ρ] in
theorem shift_density (hg : 0 < g) (hd : Measurable D) :
    (ρ.prod (normal n g)).map (fun z => (z.1,D z.1 + z.2)) =
      (ρ.prod (volume : Measure (Space n))).withDensity
        (fun z => ENNReal.ofReal (GaussianList.pdf g (z.2 - D z.1))) := by
  have hm : Measurable (fun z : A × Space n => (z.1,D z.1 + z.2)) := by fun_prop
  have hf := (GaussianList.continuous_pdf (E := Space n) g).measurable.ennreal_ofReal
  have hl : Measurable (fun z : A × Space n => ENNReal.ofReal (GaussianList.pdf g z.2)) :=
    hf.comp measurable_snd
  have hr : Measurable (fun z : A × Space n =>
      ENNReal.ofReal (GaussianList.pdf g (z.2 - D z.1))) :=
    hf.comp (measurable_snd.sub (hd.comp measurable_fst))
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφ' : Measurable (fun z : A × Space n => φ (z.1,D z.1 + z.2)) := hφ.comp hm
  rw [product_density ρ hg,lintegral_map hφ hm,
    lintegral_withDensity_eq_lintegral_mul _ hl hφ',
    lintegral_withDensity_eq_lintegral_mul _ hr hφ,
    lintegral_prod _ (hl.mul hφ').aemeasurable,lintegral_prod _ (hr.mul hφ).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← lintegral_add_left_eq_self
    (fun y : Space n => ENNReal.ofReal (GaussianList.pdf g (y - D x)) * φ (x,y)) (D x)]
  simp only [add_sub_cancel_left]

theorem shift_finite (ν : Measure (A × Space n)) [IsProbabilityMeasure ν]
    (hg : 0 < g) (hp : 0 < p) (hd : Measurable D)
    (hz : Integrable (fun z => ‖z.2‖^2) ν)
    (hy : Integrable (fun z => ‖D z.1 + z.2‖^2) ν)
    (hf : klDiv ν (ρ.prod (normal n g)) ≠ ∞) :
    klDiv (ν.map (fun z => (z.1,D z.1 + z.2))) (ρ.prod (normal n p)) ≠ ∞ := by
  let f := fun z : A × Space n => (z.1,D z.1 + z.2)
  have hm : Measurable f := by unfold f; fun_prop
  let : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hk := ne_top_of_le_ne_top hf (klDiv_map_le _ _ hm)
  have hi : Integrable (fun z => ‖z.2 - D z.1‖^2) (ν.map f) := by
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    simpa only [Function.comp_def,f,add_sub_cancel_left] using hz
  have hj : Integrable (fun z => ‖z.2‖^2) (ν.map f) := by
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    exact hy
  rw [product_density ρ hp]
  rw [show (ρ.prod (normal n g)).map f = _ from shift_density ρ hg hd] at hk
  exact (finite_pdf (ν.map f) _ hp measurable_snd hj).mpr
    ((finite_pdf (ν.map f) _ hg (measurable_snd.sub (hd.comp measurable_fst)) hi).mp hk)

end Six.OutputFinite
