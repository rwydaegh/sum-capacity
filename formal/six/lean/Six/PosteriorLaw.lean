import Six.PosteriorTilt
import Six.KernelInfo
import Letters.GaussianBlock

/-! The posterior kernel of a finite label given the Gaussian reading.
Its joint law with the reading is unchanged by resampling. -/

noncomputable section
namespace Six.Label.Resample
open Letters Letters.Entropy MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal RealInnerProductSpace

variable {ι α : Type} [Fintype ι] [Fintype α] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

private theorem component_test (p : Law ι) (x : ι → E) (i : ι) (f : E → ℝ)
    (hf : Integrable (fun g => f (x i + g)) γ) :
    Integrable (fun y => atom p x i y * f y) ∧
      p.prob i * (∫ g, f (x i + g) ∂γ) = ∫ y, atom p x i y * f y := by
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output] at hf ⊢
  have hm := (GaussianList.continuous_pdf (E := E) 1).measurable.ennreal_ofReal
  have hn : ∀ᵐ g : E ∂volume, ENNReal.ofReal (GaussianList.pdf 1 g) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hm hn] at hf
  rw [integral_withDensity_eq_integral_toReal_smul hm hn]
  simp only [ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos _).le, smul_eq_mul] at hf ⊢
  constructor
  · have h := (hf.const_mul (p.prob i)).comp_sub_right (x i)
    refine h.congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [add_sub_cancel, GaussianBlock.atom_eq, mul_assoc]
  · rw [← integral_const_mul, ← integral_add_left_eq_self (fun y => atom p x i y * f y) (x i)]
    simp only [GaussianBlock.atom_eq, add_sub_cancel_left, mul_assoc]

theorem test (p : Law ι) (x : ι → E) (f : E → ℝ)
    (hf : ∀ i, Integrable (fun g => f (x i + g)) γ) :
    (∑ i, p.prob i * ∫ g, f (x i + g) ∂γ) = ∫ y, pdf p x y * f y := by
  change _ = ∫ y, (∑ i, atom p x i y) * f y
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun i _ => (component_test p x i f (hf i)).1)]
  exact sum_congr rfl fun i _ => (component_test p x i f (hf i)).2

variable {p : Law ι} (s : Split p α) (x : ι → E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mix_pdf (y : E) :
    ∑ a, s.weight.prob a * pdf (s.post a) x y = pdf p x y := by
  simp only [← FiniteLabels.density_eq, FiniteLabels.density, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, s.mix]

def kernel (y : E) : Law α where
  prob a := s.weight.prob a * pdf (s.post a) x y / pdf p x y
  nonneg a := div_nonneg (mul_nonneg (s.weight.nonneg a) (pdf_pos _ _ _).le) (pdf_pos _ _ _).le
  total := by rw [← sum_div, mix_pdf, div_self (pdf_pos _ _ _).ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem joint (a : α) (y : E) :
    pdf p x y * (kernel s x y).prob a = s.weight.prob a * pdf (s.post a) x y :=
  mul_div_cancel₀ _ (pdf_pos _ _ _).ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pdf_cont (q : Law ι) : Continuous (pdf q x) := by
  unfold Entropy.pdf Score.density Score.component
  fun_prop

def noise (i : ι) (g : E) := kernel s x (x i + g)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem noise_cont (i : ι) (a : α) : Continuous (fun g => (noise s x i g).prob a) := by
  have hc : Continuous (fun g => x i + g) := continuous_const.add continuous_id
  exact (continuous_const.mul ((pdf_cont x _).comp hc)).div ((pdf_cont x _).comp hc)
    fun g => (pdf_pos _ _ _).ne'

def newRow (i : ι) := row (noise s x i) (noise_cont s x i)

theorem readout (a : α) (f : E → ℝ) (hf : ∀ i, Integrable (fun g => f (x i + g)) γ) :
    (∑ i, p.prob i * ∫ g, (noise s x i g).prob a * f (x i + g) ∂γ) =
      s.weight.prob a * ∑ i, (s.post a).prob i * ∫ g, f (x i + g) ∂γ := by
  unfold noise
  rw [test p x (fun y => (kernel s x y).prob a * f y)
    (fun i => prod_int _ (noise_cont s x i) a (hf i)), test (s.post a) x f hf,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc, joint, mul_assoc]

theorem marginal : (avg p (newRow s x)).prob = s.weight.prob := by
  funext a
  have ht := readout s x a (fun _ => 1) (fun _ => integrable_const _)
  simp only [mul_one, integral_const, probReal_univ, one_smul, Law.total] at ht
  exact ht

end Six.Label.Resample
