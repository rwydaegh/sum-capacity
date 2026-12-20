import Six.SyncJoinFields

/-! The innovation of a scalar statistic in a finite Gaussian
experiment. The projection property holds for every square integrable
test of the measurement, including tests formed after shifting that
measurement by a fixed second input letter. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative MMSE Real Finset Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {n : ℕ} (p : Law ι) (u : ι → Space n)
  (f g : ι → ℝ)
local notation "γ" => stdGaussian (Space n)

theorem atom_transfer (a : ι) (k : Space n → ℝ)
    (hk : Integrable (fun z => k (u a + z)) γ) :
    Integrable (fun y => atom p u a y * k y) ∧
      p.prob a * (∫ z, k (u a+z) ∂γ) = ∫ y, atom p u a y * k y := by
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output] at hk ⊢
  have hm := (GaussianList.continuous_pdf (E := Space n) 1).measurable.ennreal_ofReal
  have hn : ∀ᵐ z : Space n ∂volume, ENNReal.ofReal (GaussianList.pdf 1 z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hm hn] at hk
  rw [integral_withDensity_eq_integral_toReal_smul hm hn]
  simp only [ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos _).le,smul_eq_mul] at hk ⊢
  constructor
  · refine ((hk.const_mul (p.prob a)).comp_sub_right (u a)).congr (ae_of_all _ fun y => ?_)
    simp only [GaussianBlock.atom_eq,add_sub_cancel,mul_assoc]
  · rw [← integral_const_mul,← integral_add_left_eq_self (fun y => atom p u a y * k y) (u a)]
    simp only [GaussianBlock.atom_eq,add_sub_cancel_left,mul_assoc]

theorem atom_expectation (k : ι → Space n → ℝ)
    (hk : ∀ a, Integrable (fun z => k a (u a+z)) γ) :
    (∑ a, p.prob a * ∫ z, k a (u a+z) ∂γ) = ∫ y, ∑ a, atom p u a y * k a y := by
  rw [integral_finsetSum _ (fun a _ => (atom_transfer p u a (k a) (hk a)).1)]
  exact sum_congr rfl fun a _ => (atom_transfer p u a (k a) (hk a)).2

def datum (n : ℕ) (x : ℝ) : Noise n := (memLp_const x).toLp _

theorem datum_ae (n : ℕ) (x : ℝ) : ⇑(datum n x) =ᵐ[stdGaussian (Space n)] fun _ => x :=
  (memLp_const x).coeFn_toLp

theorem estimate_lp (a : ι) :
    MemLp (fun z => estimate p u f (u a+z)) 2 γ :=
  MemLp.of_bound ((continuous_estimate p u f).comp
    (continuous_const.add continuous_id')).aestronglyMeasurable _
    (ae_of_all _ fun _ => estimate_bound p u f _)

def fit (a : ι) : Noise n := (estimate_lp p u f a).toLp _

def miss (a : ι) := datum n (f a) - fit p u f a

theorem fit_ae (a : ι) : ⇑(fit p u f a) =ᵐ[γ] fun z => estimate p u f (u a+z) :=
  (estimate_lp p u f a).coeFn_toLp

theorem miss_ae (a : ι) :
    ⇑(miss p u f a) =ᵐ[γ] fun z => f a - estimate p u f (u a+z) := by
  filter_upwards [Lp.coeFn_sub (datum n (f a)) (fit p u f a),datum_ae n (f a),fit_ae p u f a]
    with z hz hx hy
  exact hz.trans (congrArg₂ (· - ·) hx hy)

theorem noise_inner {X Y : Noise n} {F G : Space n → ℝ}
    (hx : ⇑X =ᵐ[γ] F) (hy : ⇑Y =ᵐ[γ] G) :
    ⟪X,Y⟫ = ∫ z, F z * G z ∂γ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx,hy] with z h₁ h₂
  rw [h₁,h₂,Real.inner_apply,mul_comm]

/-- Lift the orthogonality identity into the common Gaussian Hilbert space. -/
theorem regression (Y : ι → Noise n) (k : Space n → ℝ)
    (hy : ∀ a, ⇑(Y a) =ᵐ[γ] fun z => k (u a+z)) :
    ∑ a, p.prob a * ⟪miss p u f a,Y a⟫ = 0 := by
  have hi (a : ι) : Integrable (fun z => (f a - estimate p u f (u a+z)) * k (u a+z)) γ :=
    ((memLp_const (f a)).sub (estimate_lp p u f a)).integrable_mul
      ((Lp.memLp (Y a)).ae_eq (hy a))
  have he (y : Space n) : (∑ a, atom p u a y * ((f a - estimate p u f y) * k y)) = 0 := by
    have hu := congrArg (fun r : ℝ => Entropy.pdf p u y * r * k y) (estimate_centered p u f y)
    simpa only [mul_sum,sum_mul,← mul_assoc,pdf_post,mul_zero,zero_mul] using hu
  simp_rw [fun a => noise_inner (miss_ae p u f a) (hy a)]
  rw [atom_expectation p u (fun a y => (f a - estimate p u f y) * k y) hi]
  simp only [he,integral_zero]

theorem regression_moment :
    (∑ a, p.prob a * ⟪miss p u f a,datum n (g a)⟫) =
      ∫ y, Entropy.pdf p u y * MMSE.cov p u f g y := by
  have hi (a : ι) :
      Integrable (fun z => (f a - estimate p u f (u a+z)) * g a) γ :=
    (((memLp_const (f a)).sub (estimate_lp p u f a)).integrable (by simp)).mul_const _
  simp_rw [fun a => noise_inner (miss_ae p u f a) (datum_ae n (g a))]
  rw [atom_expectation p u (fun a y => (f a - estimate p u f y) * g a) hi]
  simp only [MMSE.cov,mul_sum,← mul_assoc,pdf_post]

theorem regression_energy :
    (∑ a, p.prob a * ‖miss p u f a‖^2) = MMSE.risk p u f := by
  have ht := regression p u f (fit p u f) (estimate p u f) (fit_ae p u f)
  have he (a) : ‖miss p u f a‖^2 =
      ⟪miss p u f a,datum n (f a)⟫ - ⟪miss p u f a,fit p u f a⟫ := by
    rw [← real_inner_self_eq_norm_sq,← inner_sub_right]
    rfl
  simp only [he,mul_sub,sum_sub_distrib,ht,sub_zero]
  exact regression_moment p u f f

end Six.SyncJoin
