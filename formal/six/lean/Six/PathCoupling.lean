import Six.NoisyLaw
import Six.VectorTransport
import Six.PathData
import Six.HeatScore
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Couplings for a residual observed in Gaussian noise

We couple a single conditional residual to the Gaussian with its
reference variance. The transport bound is expressed in the normalized
units of the path. The other marginal identities apply to any coupling.
-/

noncomputable section
namespace Six.PathFlow
open Letters Letters.Channel Letters.Channel.GaussianInputs Letters.Entropy
open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The conditional residual within a label class, as a centered word. -/
def Model.noiseWord (d : Model n ι κ) (i : ι) : Word n := by
  let : MeasurableSpace κ := ⊤
  have : MeasurableSingletonClass κ := ⟨fun _ => trivial⟩
  exact { I := κ, p := d.q i, X := d.X i, centered := d.centered i }

abbrev Pair (n : ℕ) := Space n × Space n

/-- Cost in units of the Gaussian variance. -/
structure Coupling (x : Word n) (t T : ℝ) where
  μ : Measure (Pair n)
  prob : IsProbabilityMeasure μ
  first : MeasurePreserving Prod.fst μ (x.law t)
  second : MeasurePreserving Prod.snd μ (normal n T)
  cost : (∫ z, ‖z.1 - z.2‖^2 ∂μ) / T ≤ x.D t T

attribute [instance] Coupling.prob

variable {x : Word n} {t T : ℝ}

theorem coupling (x : Word n) (ht : 0 < t) (hT : 0 < T) :
    Nonempty (Coupling x t T) := by
  obtain ⟨η, hη, h₁, h₂, hc⟩ := VectorTransport.coupling (x.law t) hT
  rw [x.D_kl ht hT, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*T),
    show 2*T*(x.D t T/2) = T*x.D t T by ring] at hc
  refine ⟨η, hη, ⟨measurable_fst, h₁⟩, ⟨measurable_snd, h₂⟩, ?_⟩
  let c := fun z : Pair n => ‖z.1 - z.2‖^2
  have hm : Measurable c := by unfold c; fun_prop
  have hn : 0 ≤ᵐ[η] c := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable c η :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt hc ENNReal.ofReal_lt_top)⟩
  rw [div_le_iff₀ hT, mul_comm, ← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hT.le (x.D_nonneg ht hT)), ofReal_integral_eq_lintegral_ofReal hi hn]
  exact hc

namespace Coupling

variable (c : Coupling x t T)

theorem fst_lp : MemLp Prod.fst 2 c.μ :=
  (memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable).mpr
    (c.first.integrable_comp_of_integrable (x.law_integrable _))

theorem snd_lp : MemLp Prod.snd 2 c.μ :=
  (memLp_two_iff_integrable_sq_norm measurable_snd.aestronglyMeasurable).mpr
    (c.second.integrable_comp_of_integrable (normal_energy _ _))

theorem delta_lp : MemLp (fun z => z.1 - z.2) 2 c.μ := c.fst_lp.sub c.snd_lp

theorem delta_mean : (∫ z, z.1 - z.2 ∂c.μ) = 0 := by
  rw [integral_sub (c.fst_lp.integrable (by norm_num)) (c.snd_lp.integrable (by norm_num))]
  have hf : (∫ z, z.1 ∂c.μ) = ∫ y, y ∂x.law t :=
    c.first.hasLaw.integral_comp (f := id) (by fun_prop)
  have hg : (∫ z, z.2 ∂c.μ) = ∫ y, y ∂normal n T :=
    c.second.hasLaw.integral_comp (f := id) (by fun_prop)
  rw [hf, hg, x.law_mean, normal, integral_map (by fun_prop) (by fun_prop), integral_smul,
    integral_id_stdGaussian, smul_zero, sub_zero]

theorem fst_moment (ht : 0 ≤ t) :
    (∫ z, ‖z.1‖^2 ∂c.μ) = x.energy + n*t := by
  have hm : Measurable (fun y : Space n => ‖y‖^2) := by fun_prop
  exact (c.first.hasLaw.integral_comp hm.aestronglyMeasurable).trans (x.law_moment ht)

theorem snd_moment (hT : 0 ≤ T) : (∫ z, ‖z.2‖^2 ∂c.μ) = n*T := by
  have hm : Measurable (fun y : Space n => ‖y‖^2) := by fun_prop
  refine (c.second.hasLaw.integral_comp hm.aestronglyMeasurable).trans ?_
  rw [normal,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hT]
  rw [integral_const_mul, MarkFisher.second, finrank_euclideanSpace_fin, mul_comm]

theorem fst_test {F : Space n → ℝ} (hF : Measurable F) (hi : Integrable (fun z => F z.1) c.μ) :
    (∫ z, F z.1 ∂c.μ) = ∑ j, x.p.prob j * ∫ w, F (x.X j + w) ∂normal n t := by
  have hy : Integrable F (x.law t) := (c.first.integrable_comp hF.aestronglyMeasurable).mp hi
  have h := Noisy.law_index x t
  have hp := h.integrable_comp_of_integrable hy
  refine (c.first.hasLaw.integral_comp hF.aestronglyMeasurable).trans ?_
  rw [← h.hasLaw.integral_comp hF.aestronglyMeasurable, integral_prod _ hp, Law.integral_dist]
  rfl

theorem snd_test {F : Space n → ℝ} (hF : Measurable F) :
    (∫ z, F z.2 ∂c.μ) = ∫ w, F (√T • w) ∂stdGaussian (Space n) := by
  refine (c.second.hasLaw.integral_comp hF.aestronglyMeasurable).trans ?_
  rw [normal,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

end Coupling

end Six.PathFlow
