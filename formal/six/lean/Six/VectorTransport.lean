import Six.TensorTransport
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Quadratic transport on a Euclidean space and its images by invertible
linear maps. We use a kernel so that the Gaussian marginal is the same
at every value of the conditioning variable. -/
noncomputable section

namespace Six.VectorTransport

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Six.Transport
open scoped ENNReal

variable {n : ℕ} {U : Type} [MeasurableSpace U] {q : ℝ}

abbrev ProductBound (n : ℕ) :=
  Bound (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (fun p => ENNReal.ofReal (∑ i, (p.1 i - p.2 i)^2))

/-- The product cost is the squared Euclidean norm in the channel space. -/
theorem standard_of_pi (h : ProductBound n) :
    Bound (stdGaussian (Space n)) (fun p => ENNReal.ofReal (‖p.1 - p.2‖^2)) := by
  let e : (Fin n → ℝ) ≃ᵐ Space n := MeasurableEquiv.toLp 2 _
  have he : (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map e = stdGaussian (Space n) :=
    map_pi_eq_stdGaussian
  let γ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let c := fun p : (Fin n → ℝ) × (Fin n → ℝ) => ENNReal.ofReal (∑ i, (p.1 i - p.2 i)^2)
  let d := fun p : Space n × Space n => ENNReal.ofReal (‖p.1 - p.2‖^2)
  have hec : ∀ x y, d (e x,e y) = ENNReal.ofReal (∑ i, (x i - y i)^2) := by
    intro x y
    simp only [d, EuclideanSpace.real_norm_sq_eq]
    rfl
  have hd : Measurable d := by unfold d; fun_prop
  have hf : Bound ((Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map e) d :=
    @Bound.map (Fin n → ℝ) (Space n) _ _ γ c d inferInstance h e hd hec
  rw [he] at hf
  exact @hf

/-- If L is a square root of the reference covariance, its inverse
measures the cost in whitened coordinates. -/
theorem covariance_of_pi (h : ProductBound n) (L : Space n ≃L[ℝ] Space n) :
    Bound ((stdGaussian (Space n)).map L)
      (fun p => ENNReal.ofReal (‖L.symm (p.1 - p.2)‖^2)) := by
  refine Bound.map (standard_of_pi h) L.toHomeomorph.toMeasurableEquiv (by fun_prop) ?_
  intro x y
  change ENNReal.ofReal (‖L.symm (L x - L y)‖^2) = _
  rw [← map_sub, L.symm_apply_apply]

private def scale (n : ℕ) (hq : 0 < q) : Space n ≃L[ℝ] Space n :=
  (LinearEquiv.smulOfUnit (M := Space n) (Units.mk0 (Real.sqrt q) (by positivity))).toContinuousLinearEquiv

private theorem scale_cost (hq : 0 < q) (x : Space n) :
    ENNReal.ofReal (‖x‖^2) =
      ENNReal.ofReal q * ENNReal.ofReal (‖(scale n hq).symm x‖^2) := by
  have he : Real.sqrt q • (scale n hq).symm x = x := (scale n hq).apply_symm_apply x
  have hd := congrArg (fun y => ‖y‖^2) he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg q), mul_pow,
    Real.sq_sqrt hq.le] at hd
  rw [← ENNReal.ofReal_mul hq.le, hd]

theorem conditional_of_pi (h : ProductBound n) (θ : Kernel U (Space n)) [IsMarkovKernel θ]
    (hq : 0 < q) :
    ∃ κ : Kernel U (Space n × Space n), IsMarkovKernel κ ∧
      (∀ u, (κ u).map Prod.fst = θ u) ∧ (∀ u, (κ u).map Prod.snd = GaussianInputs.normal n q) ∧
      ∀ u, (∫⁻ v, ENNReal.ofReal (‖v.1 - v.2‖^2) ∂κ u) ≤
        ENNReal.ofReal (2*q) * klDiv (θ u) (GaussianInputs.normal n q) := by
  obtain ⟨κ,hκ,h₁,h₂,hcost⟩ := covariance_of_pi h (scale n hq) θ
  refine ⟨κ,hκ,h₁,h₂,?_⟩
  intro u
  rw [show (fun v : Space n × Space n => ENNReal.ofReal (‖v.1 - v.2‖^2)) =
    (fun v => ENNReal.ofReal q * ENNReal.ofReal (‖(scale n hq).symm (v.1 - v.2)‖^2)) from
    funext fun _ => scale_cost hq _]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hcost u) (ENNReal.ofReal q)).trans_eq ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal q), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  rfl

theorem coupling_of_pi (h : ProductBound n) (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (hq : 0 < q) :
    ∃ η : Measure (Space n × Space n), IsProbabilityMeasure η ∧
      η.map Prod.fst = μ ∧ η.map Prod.snd = GaussianInputs.normal n q ∧
      (∫⁻ v, ENNReal.ofReal (‖v.1 - v.2‖^2) ∂η) ≤
        ENNReal.ofReal (2*q) * klDiv μ (GaussianInputs.normal n q) := by
  obtain ⟨κ,hκ,h₁,h₂,hcost⟩ := conditional_of_pi h (Kernel.const Unit μ) hq
  exact ⟨κ (),inferInstance,h₁ (),h₂ (),hcost ()⟩

theorem standard (n : ℕ) :
    Bound (stdGaussian (Space n)) (fun p => ENNReal.ofReal (‖p.1 - p.2‖^2)) :=
  standard_of_pi (gaussian_pi n)

theorem covariance (L : Space n ≃L[ℝ] Space n) :
    Bound ((stdGaussian (Space n)).map L)
      (fun p => ENNReal.ofReal (‖L.symm (p.1 - p.2)‖^2)) :=
  covariance_of_pi (gaussian_pi n) L

/-- An isotropic reference with variance q in each direction. -/
theorem conditional (θ : Kernel U (Space n)) [IsMarkovKernel θ] (hq : 0 < q) :
    ∃ κ : Kernel U (Space n × Space n), IsMarkovKernel κ ∧
      (∀ u, (κ u).map Prod.fst = θ u) ∧ (∀ u, (κ u).map Prod.snd = GaussianInputs.normal n q) ∧
      ∀ u, (∫⁻ v, ENNReal.ofReal (‖v.1 - v.2‖^2) ∂κ u) ≤
        ENNReal.ofReal (2*q) * klDiv (θ u) (GaussianInputs.normal n q) :=
  conditional_of_pi (gaussian_pi n) θ hq

theorem coupling (μ : Measure (Space n)) [IsProbabilityMeasure μ] (hq : 0 < q) :
    ∃ η : Measure (Space n × Space n), IsProbabilityMeasure η ∧
      η.map Prod.fst = μ ∧ η.map Prod.snd = GaussianInputs.normal n q ∧
      (∫⁻ v, ENNReal.ofReal (‖v.1 - v.2‖^2) ∂η) ≤
        ENNReal.ofReal (2*q) * klDiv μ (GaussianInputs.normal n q) :=
  coupling_of_pi (gaussian_pi n) μ hq

open scoped ProbabilityTheory

/-- Given the original pair (U,Y), sample a partner from a kernel of
that pair. Its joint law with U is exactly the product reference law.
The cost is bounded by the doubled divergence of the joint experiment. -/
theorem draw (μ : Measure (U × Space n)) [IsProbabilityMeasure μ] (L : Space n ≃L[ℝ] Space n) :
    let γ := (stdGaussian (Space n)).map L
    ∃ K : Kernel (U × Space n) (Space n), IsMarkovKernel K ∧
      (μ ⊗ₘ K).map (fun p => (p.1.1,p.2)) = μ.fst.prod γ ∧
      (∫⁻ p, ENNReal.ofReal (‖L.symm (p.1.2 - p.2)‖^2) ∂(μ ⊗ₘ K)) ≤
        2 * klDiv μ (μ.fst.prod γ) := by
  intro γ
  let : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).mpr inferInstance
  obtain ⟨κ,hκ,h₁,h₂,hcost⟩ := covariance L μ.condKernel
  have he₁ : κ.fst = μ.condKernel := Kernel.ext fun u => (Kernel.fst_apply κ u).trans (h₁ u)
  have he₂ : κ.map Prod.snd = Kernel.const U γ :=
    Kernel.ext fun u => (Kernel.map_apply κ measurable_snd u).trans (h₂ u)
  have he : μ ⊗ₘ κ.condKernel = (μ.fst ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm := by
    have hh := Measure.compProd_assoc (μ := μ.fst) (κ := κ.fst) (η := κ.condKernel)
    rw [κ.disintegrate κ.condKernel, he₁, μ.disintegrate μ.condKernel] at hh
    exact hh.symm
  refine ⟨κ.condKernel, inferInstance, ?_, ?_⟩
  · rw [he, Measure.map_map (by fun_prop) (by fun_prop)]
    change (μ.fst ⊗ₘ κ).map (Prod.map id Prod.snd) = _
    rw [← Measure.compProd_map measurable_snd, he₂, Measure.compProd_const]
  · have hb := conditional_kl_le μ.fst μ.condKernel (Kernel.const U γ)
    rw [μ.disintegrate μ.condKernel, Measure.compProd_const] at hb
    rw [he, lintegral_map (by fun_prop) (by fun_prop), Measure.lintegral_compProd (by fun_prop)]
    refine le_trans ?_ (mul_le_mul_right hb 2)
    rw [← lintegral_const_mul' 2 _ (by norm_num)]
    exact lintegral_mono fun u => hcost u

end Six.VectorTransport
