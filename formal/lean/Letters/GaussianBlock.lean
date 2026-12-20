import Letters.InformationDerivative
import Letters.Standard

/-! Projections of standard Gaussian noise and of finite mixtures of its translates. -/
noncomputable section

namespace Letters.GaussianBlock

open MeasureTheory ProbabilityTheory InformationDerivative Entropy
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def project (a b : ℝ) (x : Pair.Space n) : V n :=
  WithLp.toLp 2 (fun i => a * x (.inl i) + b * x (.inr i))

def embed (a b : ℝ) (x : V n) : Pair.Space n :=
  WithLp.toLp 2 (Sum.elim (fun i => a * x i) (fun i => b * x i))

theorem measurable_project (a b : ℝ) : Measurable (project (n := n) a b) := by
  apply Continuous.measurable
  unfold project
  fun_prop

theorem project_add (a b : ℝ) (x y : Pair.Space n) :
    project a b (x + y) = project a b x + project a b y := by
  ext i
  simp [project]
  ring

theorem project_embed (a b c d : ℝ) (x : V n) :
    project a b (embed c d x) = (a*c + b*d) • x := by
  ext i
  simp [project, embed]
  ring

theorem inner_project (a b : ℝ) (x : Pair.Space n) (y : V n) :
    ⟪project a b x, y⟫ = ⟪x, embed a b y⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [project, embed]
  ring

theorem norm_embed {a b : ℝ} (h : a^2 + b^2 = 1) (y : V n) : ‖embed a b y‖ = ‖y‖ := by
  have he := inner_project a b (embed a b y) y
  rw [project_embed, ← sq, ← sq, h, one_smul,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

theorem gaussian {a b : ℝ} (h : a^2 + b^2 = 1) :
    (stdGaussian (Pair.Space n)).map (project a b) = stdGaussian (V n) := by
  have hm := measurable_project (n := n) a b
  let : IsProbabilityMeasure ((stdGaussian (Pair.Space n)).map (project a b)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [← show charFun (stdGaussian (Pair.Space n)) (embed a b t) =
       charFun (stdGaussian (V n)) t by rw [charFun_stdGaussian, charFun_stdGaussian, norm_embed h],
    charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [inner_project]

section Finite

variable {E F ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (p : Law ι) (z : ι → E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem atom_eq (i : ι) (y : E) :
    atom p z i y = p.prob i * GaussianList.pdf 1 (y - z i) := by
  unfold atom Score.component GaussianList.pdf GaussianList.mass
  change p.prob i / (Real.pi / (2 : ℝ)⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-(2 * 1)⁻¹ * ‖y - z i‖ ^ 2) = _
  rw [show -(2 * (1 : ℝ))⁻¹ * ‖y - z i‖ ^ 2 = -‖y - z i‖ ^ 2 / (2 * 1) by ring,
    show Real.pi / (2 : ℝ)⁻¹ = 2 * Real.pi * 1 by ring]
  ring

theorem output_apply {s : Set E} (hs : MeasurableSet s) :
    output p z s = ∑ i, ENNReal.ofReal (p.prob i) *
      stdGaussian E ((fun u => z i + u) ⁻¹' s) := by
  rw [output, Empirical.output, withDensity_apply _ hs]
  change (∫⁻ y in s, ENNReal.ofReal (∑ i, atom p z i y)) = _
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => atom_nonneg p z i _)]
  rw [lintegral_finsetSum _ (fun i _ => (show Continuous (atom p z i) by
    unfold atom Score.component; fun_prop).measurable.ennreal_ofReal)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [atom_eq, ENNReal.ofReal_mul (p.nonneg i)]
  have hm : Measurable (fun y => ENNReal.ofReal (GaussianList.pdf 1 (y - z i))) :=
    ((GaussianList.continuous_pdf 1).measurable.comp
      (measurable_id.sub (measurable_const (a := z i)))).ennreal_ofReal
  rw [lintegral_const_mul _ hm]
  congr 1
  have h : Measurable (fun u => z i + u) := by fun_prop
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output,
    withDensity_apply _ (hs.preimage h), ← lintegral_indicator (hs.preimage h),
    ← lintegral_indicator hs, ← lintegral_add_left_eq_self
      (s.indicator fun y => ENNReal.ofReal (GaussianList.pdf 1 (y - z i))) (z i)]
  apply lintegral_congr
  intro u
  simp [Set.indicator]
  rfl

theorem map_gaussian {f : E → F} (hm : Measurable f) (ha : ∀ x y, f (x + y) = f x + f y)
    (hg : (stdGaussian E).map f = stdGaussian F) :
    (output p z).map f = output p (f ∘ z) := by
  ext s hs
  rw [Measure.map_apply hm hs, output_apply _ _ (hm hs), output_apply _ _ hs, ← hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply hm (hs.preimage (by fun_prop))]
  simp only [Set.preimage, Set.mem_ofPred, ha, Function.comp_apply]

end Finite

theorem output_map {ι : Type*} [Fintype ι] (p : Law ι) (z : ι → Pair.Space n)
    {a b : ℝ} (h : a^2 + b^2 = 1) :
    (output p z).map (project a b) = output p (project a b ∘ z) :=
  map_gaussian p z (measurable_project _ _) (project_add _ _) (gaussian h)



end Letters.GaussianBlock

