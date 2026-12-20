import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw

/-! A common sample space for all tests at the first receiver. The
private vector and the channel noise occupy two extra Gaussian slots.
The uniform draws form a separate product, one draw for each bit. -/
noncomputable section

namespace Letters.Ensemble
open MeasureTheory ProbabilityTheory

abbrev Slot (ι : Type*) := Option (Option ι)
abbrev Sample (ι E : Type*) := (Slot ι → E) × (ι → ℝ)

def uniform : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

instance uniform_prob : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform, Real.volume_Icc]

variable (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]

def gaussians := Measure.pi (fun _ : Slot ι => stdGaussian E)
def draws := Measure.pi (fun _ : ι => uniform)
def law : Measure (Sample ι E) := (gaussians ι E).prod (draws ι)

instance gaussians_prob [BorelSpace E] : IsProbabilityMeasure (gaussians ι E) := by
  unfold gaussians
  infer_instance

instance draws_prob : IsProbabilityMeasure (draws ι) := by
  unfold draws
  infer_instance

instance law_prob [BorelSpace E] : IsProbabilityMeasure (law ι E) := by
  unfold law
  infer_instance

variable {ι E}

def X (i : Slot ι) (ω : Sample ι E) := ω.1 i
def U (i : ι) (ω : Sample ι E) := ω.2 i

omit [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_X (i : Slot ι) : Measurable (X (E := E) i) :=
  (measurable_pi_apply i).comp measurable_fst

omit [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_U (i : ι) : Measurable (U (E := E) i) :=
  (measurable_pi_apply i).comp measurable_snd

theorem X_law [BorelSpace E] (i : Slot ι) : HasLaw (X i) (stdGaussian E) (law ι E) :=
  ((measurePreserving_eval (fun _ : Slot ι => stdGaussian E) i).comp
    (measurePreserving_fst (μ := gaussians ι E) (ν := draws ι))).hasLaw

theorem U_law [BorelSpace E] (i : ι) : HasLaw (U i) uniform (law ι E) :=
  ((measurePreserving_eval (fun _ : ι => uniform) i).comp
    (measurePreserving_snd (μ := gaussians ι E) (ν := draws ι))).hasLaw

theorem independent [BorelSpace E] : iIndepFun X (law ι E) := by
  apply (iIndepFun_iff_hasLaw_pi_pi (X_law (ι := ι) (E := E))).2
  exact (measurePreserving_fst (μ := gaussians ι E) (ν := draws ι)).hasLaw

theorem uniforms_independent [BorelSpace E] : iIndepFun U (law ι E) := by
  apply (iIndepFun_iff_hasLaw_pi_pi (U_law (ι := ι) (E := E))).2
  exact (measurePreserving_snd (μ := gaussians ι E) (ν := draws ι)).hasLaw

theorem independent_draw [BorelSpace E] {F : Type*} [MeasurableSpace F] {f : (Slot ι → E) → F}
    (hf : Measurable f) (i : ι) : IndepFun (fun ω => f ω.1) (U i) (law ι E) :=
  indepFun_prod (μ := gaussians ι E) (ν := draws ι) hf (measurable_pi_apply i)

end Letters.Ensemble
