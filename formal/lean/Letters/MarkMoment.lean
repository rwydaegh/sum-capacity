import Mathlib.Probability.Distributions.Gaussian.Fernique
import Letters.Marks
import Letters.Projection
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! A correlated Gaussian observation gives an explicit predictor for
the marks. Only a one-dimensional moment of the logistic law enters its cost. -/
noncomputable section

namespace Letters.MarkMoment
open MeasureTheory ProbabilityTheory Real Marks
open scoped InnerProductSpace

variable {x b : ℝ}

theorem pointwise (hb : 1 ≤ b) (hx : b ≤ 2*x) (z : ℝ) :
    mark x b z * z ≤ (b+1) * exp (b*(z-b)) := by
  rcases le_total z b with h | h
  · have hm := envelope (by linarith : 0 ≤ b) hx z
    calc
      _ ≤ mark x b z * (b+1) := mul_le_mul_of_nonneg_left (by linarith) (mark_pos _ _ _).le
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm (by linarith)
  · have he : z ≤ b + b*(z-b) := by nlinarith
    have hu := add_one_le_exp (b*(z-b))
    have ht : 1 ≤ exp (b*(z-b)) := one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr h))
    refine (mul_le_of_le_one_left (by linarith : 0 ≤ z) (mark_le_one x b z)).trans ?_
    nlinarith

theorem normal_integrable : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
  IsGaussian.integrable_id

theorem mark_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (hU : HasLaw U (gaussianReal 0 1) μ) (hV : Integrable V μ) (x b : ℝ) :
    Integrable (fun ω => mark x b (U ω) * V ω) μ := by
  have hm := hU.integrable_comp (mark_integrable x b)
  refine hV.norm.mono' (hm.aestronglyMeasurable.mul hV.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [norm_mul, Real.norm_of_nonneg (mark_pos x b (U ω)).le]
  exact mul_le_of_le_one_left (norm_nonneg (V ω)) (mark_le_one x b (U ω))

theorem weighted (hb : 1 ≤ b) (hx : b ≤ 2*x) :
    (∫ z, mark x b z * z ∂gaussianReal 0 1) ≤ (b+1) * exp (-(b^2)/2) := by
  have hi := mark_mul HasLaw.id normal_integrable x b
  have hu := ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) b).const_mul
    (exp (-(b^2)))).const_mul (b+1)
  have ht := integral_mono hi hu (fun z => by
    change mark x b z * z ≤ (b+1) * (exp (-(b^2)) * exp (b*z))
    rw [← exp_add, show -(b^2) + b*z = b*(z-b) by ring]
    exact pointwise hb hx z)
  rw [integral_const_mul, integral_const_mul] at ht
  change _ ≤ (b+1) * (exp (-(b^2)) * mgf (fun z => z) (gaussianReal 0 1) b) at ht
  rw [mgf_fun_id_gaussianReal, ← exp_add] at ht
  norm_num at ht
  convert ht using 3
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V Y : Ω → ℝ} {ρ c : ℝ}

theorem compare (hb : 1 ≤ b) (hx : b ≤ 2*x) (hr : ρ ≤ 1)
    (hu : HasLaw U (gaussianReal 0 1) μ) (hv : HasLaw V (gaussianReal 0 1) μ)
    (hi : IndepFun U V μ) (hy : ∀ ω, Y ω = ρ * U ω + c * V ω) :
    (∫ ω, mark x b (U ω) * (U ω - Y ω) ∂μ) ≤
      (1-ρ) * ((b+1) * exp (-(b^2)/2)) := by
  have hu' : Integrable U μ := hu.integrable_comp normal_integrable
  have hv' : Integrable V μ := hv.integrable_comp normal_integrable
  have hm : Measurable (mark x b) := by unfold mark; fun_prop
  have hind : IndepFun (fun ω => mark x b (U ω)) V μ := hi.comp hm measurable_id
  have hz : (∫ ω, mark x b (U ω) * V ω ∂μ) = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral
      (hu.integrable_comp (mark_integrable x b)).aestronglyMeasurable hv'.aestronglyMeasurable]
    have he : (∫ ω, V ω ∂μ) = 0 :=
      (hv.integral_comp normal_integrable.aestronglyMeasurable).trans integral_id_gaussianReal
    rw [he,mul_zero]
  have hid (ω : Ω) : mark x b (U ω) * (U ω - Y ω) =
      (1-ρ)*(mark x b (U ω)*U ω) - c*(mark x b (U ω)*V ω) := by rw [hy]; ring
  simp_rw [hid]
  rw [integral_sub ((mark_mul hu hu' x b).const_mul (1-ρ)) ((mark_mul hu hv' x b).const_mul c),
    integral_const_mul, integral_const_mul, hz, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left
    ((hu.integral_comp (mark_mul HasLaw.id normal_integrable x b).aestronglyMeasurable).trans_le
      (weighted hb hx)) (sub_nonneg.mpr hr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]

def pair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] :=
  (stdGaussian E).prod (stdGaussian E)

instance pair_prob [BorelSpace E] : IsProbabilityMeasure (pair E) := by unfold pair; infer_instance

def noisy (ρ c : ℝ) (ω : E × E) := ρ • ω.1 + c • ω.2

theorem fst_law [BorelSpace E] : HasLaw Prod.fst (stdGaussian E) (pair E) := measurePreserving_fst.hasLaw

theorem snd_law [BorelSpace E] : HasLaw Prod.snd (stdGaussian E) (pair E) := measurePreserving_snd.hasLaw

theorem pair_independent [BorelSpace E] : IndepFun Prod.fst Prod.snd (pair E) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

variable [BorelSpace E]

theorem noise_law {d : E} (hd : ‖d‖ = 1) (hs : ρ^2 + c^2 = 1) :
    HasLaw (fun ω => ⟪d,noisy ρ c ω⟫_ℝ) (gaussianReal 0 1) (pair E) := by
  have h := Projection.projected_sum (D := fun _ => d) measurable_const (fun _ => hd)
    fst_law snd_law pair_independent (indepFun_const_left _ _) ρ c
  have he : (ρ^2).toNNReal + (c^2).toNNReal = 1 := by
    apply NNReal.eq
    simpa [sq_nonneg] using hs
  rw [he] at h
  exact h

theorem projection {d : E} (hd : ‖d‖ = 1) (hb : 1 ≤ b) (hx : b ≤ 2*x) (hr : ρ ≤ 1) (c : ℝ) :
    (∫ ω : E × E, mark x b ⟪d,ω.1⟫_ℝ * (⟪d,ω.1⟫_ℝ - ⟪d,noisy ρ c ω⟫_ℝ) ∂pair E)
      ≤ (1-ρ) * ((b+1) * exp (-(b^2)/2)) := by
  refine compare (c := c) hb hx hr (Projection.fixed hd fst_law) (Projection.fixed hd snd_law)
    (pair_independent.comp (measurable_const.inner measurable_id) (measurable_const.inner measurable_id)) ?_
  intro ω
  simp [noisy,inner_add_right,real_inner_smul_right]

end Letters.MarkMoment
