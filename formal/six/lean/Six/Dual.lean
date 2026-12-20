import Six.LabelCorrelation

/-! The two conditional averages are adjoints. Test the forward bound on the
backward average of a scalar observation, then sum over an orthonormal basis. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy Letters.InformationDerivative MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

/-- Integrating a test one component at a time also works at zero prior mass. -/
theorem integrate_letters (p : Law ι) (x : ι → E) (g : ι → E → ℝ)
    (hg : ∀ i, Integrable (fun z => g i (x i + z)) γ) :
    Integrable (fun y => ∑ i, atom p x i y * g i y) ∧
    (∫ y, ∑ i, atom p x i y * g i y) = ∑ i, p.prob i * ∫ z, g i (x i + z) ∂γ := by
  have ha (i : ι) : Integrable (fun y => atom p x i y * g i y) ∧
      (∫ y, atom p x i y * g i y) = p.prob i * ∫ z, g i (x i + z) ∂γ := by
    have hi := hg i
    rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output] at hi ⊢
    have hm := (GaussianList.continuous_pdf (E := E) 1).measurable.ennreal_ofReal
    have hn : ∀ᵐ z : E ∂volume, ENNReal.ofReal (GaussianList.pdf 1 z) < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul' hm hn] at hi
    rw [integral_withDensity_eq_integral_toReal_smul hm hn]
    simp only [ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos _).le, smul_eq_mul] at hi ⊢
    constructor
    · simpa only [add_sub_cancel, GaussianBlock.atom_eq, mul_assoc] using
        (hi.const_mul (p.prob i)).comp_sub_right (x i)
    · rw [← integral_const_mul,
        ← integral_add_left_eq_self (fun y => atom p x i y * g i y) (x i)]
      simp only [GaussianBlock.atom_eq, add_sub_cancel_left, mul_assoc]
  refine ⟨integrable_finsetSum _ (fun i _ => (ha i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (ha i).1)]
  exact sum_congr rfl fun i _ => (ha i).2

variable {x : ι → E} {p : Law ι} {ρ : ℝ}

/-- The posterior of the conditional average is tested against the observation.
The square of their difference after scaling gives the sharp constant. -/
theorem dual_scalar (hρ : 0 < ρ)
    (hforward : ∀ a : ι → ℝ, (∑ i, p.prob i * a i) = 0 →
      (∫ y, pdf p x y * (∑ i, post p x y i * a i)^2) ≤ ρ * ∑ i, p.prob i * a i ^ 2)
    (f : E → ℝ) (hf : ∀ i, MemLp (fun z => f (x i + z)) 2 γ)
    (h0 : ∑ i, p.prob i * (∫ z, f (x i + z) ∂γ) = 0) :
    (∑ i, p.prob i * (∫ z, f (x i + z) ∂γ)^2) ≤
      ρ * ∑ i, p.prob i * ∫ z, f (x i + z)^2 ∂γ := by
  let a (i : ι) := ∫ z, f (x i + z) ∂γ
  let b (y : E) := ∑ i, post p x y i * a i
  have hb := integrable_post_sq p x a
  have hb' := hforward a h0
  have hcross := integrate_letters p x (fun i y => a i * f y)
    (fun i => ((hf i).integrable (by simp)).const_mul _)
  have he (y : E) : (∑ i, atom p x i y * (a i * f y)) = pdf p x y * b y * f y := by
    simp only [b, mul_sum, ← mul_assoc, pdf_post, sum_mul]
  simp_rw [he, integral_const_mul] at hcross
  have hsq := integrate_letters p x (fun _ y => f y ^ 2) (fun i => (hf i).integrable_sq)
  have hp (y : E) : (∑ i, atom p x i y * f y ^ 2) = pdf p x y * f y ^ 2 := by
    rw [← sum_mul]
    rfl
  simp_rw [hp] at hsq
  have hu : (∫ y, 2 * ρ * (pdf p x y * b y * f y)) ≤
      ∫ y, pdf p x y * b y ^ 2 + ρ ^ 2 * (pdf p x y * f y ^ 2) := by
    refine integral_mono (hcross.1.const_mul _) (hb.add (hsq.1.const_mul _)) (fun y => ?_)
    change 2 * ρ * (pdf p x y * b y * f y) ≤
      pdf p x y * b y ^ 2 + ρ ^ 2 * (pdf p x y * f y ^ 2)
    linarith only [mul_nonneg (pdf_pos p x y).le (sq_nonneg (b y - ρ * f y))]
  rw [integral_const_mul, hcross.2, integral_add hb (hsq.1.const_mul _), integral_const_mul,
    hsq.2] at hu
  change 2 * ρ * (∑ i, p.prob i * (a i * a i)) ≤
    (∫ y, pdf p x y * b y ^ 2) + ρ ^ 2 * ∑ i, p.prob i * ∫ z, f (x i + z)^2 ∂γ at hu
  simp_rw [← sq] at hu
  change (∫ y, pdf p x y * b y ^ 2) ≤ ρ * ∑ i, p.prob i * a i ^ 2 at hb'
  change (∑ i, p.prob i * a i ^ 2) ≤ _
  apply (mul_le_mul_iff_right₀ hρ).mp
  linarith only [hu, hb']

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The same squared correlation coefficient works for vector observations. -/
theorem dual_vector (hρ : 0 < ρ)
    (hforward : ∀ a : ι → ℝ, (∑ i, p.prob i * a i) = 0 →
      (∫ y, pdf p x y * (∑ i, post p x y i * a i)^2) ≤ ρ * ∑ i, p.prob i * a i ^ 2)
    (f : E → F) (hf : ∀ i, MemLp (fun z => f (x i + z)) 2 γ)
    (h0 : ∑ i, p.prob i • (∫ z, f (x i + z) ∂γ) = 0) :
    (∑ i, p.prob i * ‖∫ z, f (x i + z) ∂γ‖^2) ≤
      ρ * ∑ i, p.prob i * ∫ z, ‖f (x i + z)‖^2 ∂γ := by
  let e := stdOrthonormalBasis ℝ F
  have ha (v : F) (i : ι) : (∫ z, ⟪v, f (x i + z)⟫ ∂γ) = ⟪v, ∫ z, f (x i + z) ∂γ⟫ :=
    integral_inner ((hf i).integrable (by simp)) v
  have hv (v : F) : (∑ i, p.prob i * ⟪v, ∫ z, f (x i + z) ∂γ⟫^2) ≤
      ρ * ∑ i, p.prob i * ∫ z, ⟪v, f (x i + z)⟫^2 ∂γ := by
    simp_rw [← ha]
    refine dual_scalar hρ hforward (fun y => ⟪v, f y⟫) (fun i => (hf i).const_inner v) ?_
    simp_rw [ha, ← real_inner_smul_right, ← inner_sum, h0, inner_zero_right]
  have h := sum_le_sum (s := univ) (fun j _ => hv (e j))
  rw [sum_comm, ← mul_sum, sum_comm (s := univ) (t := univ)
    (f := fun j i => p.prob i * ∫ z, ⟪e j, f (x i + z)⟫^2 ∂γ)] at h
  have hs (i : ι) : (∑ j, ∫ z, ⟪e j, f (x i + z)⟫^2 ∂γ) =
      ∫ z, ‖f (x i + z)‖^2 ∂γ := by
    rw [← integral_finsetSum _ (fun j _ => ((hf i).const_inner (𝕜 := ℝ) (e j)).integrable_sq)]
    simp_rw [e.sum_sq_inner_right]
  simpa only [← mul_sum, e.sum_sq_inner_right, hs] using h

/-- The squared correlation bound in the reverse direction, for any finite
dimensional real inner product space of observation statistics. -/
theorem NoGain.dual {c : ℝ} (h : NoGain x c p) (hc : 1 < c)
    (f : E → F) (hf : ∀ i, MemLp (fun z => f (x i + z)) 2 γ)
    (h0 : ∑ i, p.prob i • (∫ z, f (x i + z) ∂γ) = 0) :
    (∑ i, p.prob i * ‖∫ z, f (x i + z) ∂γ‖^2) ≤
      (c-1)/c * ∑ i, p.prob i * ∫ z, ‖f (x i + z)‖^2 ∂γ :=
  dual_vector (div_pos (sub_pos.mpr hc) (zero_lt_one.trans hc)) (h.correlation hc) f hf h0

end Six.Label
