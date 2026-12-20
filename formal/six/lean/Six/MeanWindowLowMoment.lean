import Six.DirectSimHeats

/-! A directional estimate for a low signal and five noise terms.
The joining can correlate the noise terms arbitrarily. -/

noncomputable section
namespace Six.MeanWindowLow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {g K : ℝ} {f : Ω → ℝ}

def Moment (μ : Measure Ω) (g : ℝ) (f : Ω → ℝ) (K : ℝ) : Prop :=
  Integrable (fun ω => (f ω)^2) μ ∧ g * (∫ ω, (f ω)^2 ∂μ) ≤ K

theorem Moment.comp (h : Moment μ g f K) {X : Ξ → Ω} (hx : MeasurePreserving X ν μ) :
    Moment ν g (fun ω => f (X ω)) K :=
  ⟨hx.integrable_comp_of_integrable h.1,by
    have he := hx.hasLaw.integral_comp h.1.aestronglyMeasurable
    simp only [Function.comp_def] at he
    rw [he]
    exact h.2⟩

theorem basic (a b c d e f : ℝ) :
    (a+b+c+d-e-f)^2 ≤ 6/5*a^2 + 30*(b^2+c^2+d^2+e^2+f^2) := by
  have h : (b+c+d-e-f)^2 ≤ 5*(b^2+c^2+d^2+e^2+f^2) := by
    linear_combination sq_nonneg (b-c) + sq_nonneg (b-d) + sq_nonneg (b+e) +
      sq_nonneg (b+f) + sq_nonneg (c-d) + sq_nonneg (c+e) + sq_nonneg (c+f) +
      sq_nonneg (d+e) + sq_nonneg (d+f) + sq_nonneg (e-f)
  linear_combination 6 * h + sq_nonneg (a - 5*(b+c+d-e-f)) / 5

theorem combine {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : 0 ≤ g)
    {A B C D E F Z : Ω → ℝ}
    (ha : Moment μ g A (3/4*(u+v)))
    (hb : Moment μ g B (1/1000*u)) (hc : Moment μ g C (1/1000*v))
    (hd : Moment μ g D (1/1000*v)) (he : Moment μ g E (1/1000*u))
    (hf : Moment μ g F (1/1000*v))
    (hz : ∀ ω, Z ω = A ω + B ω + C ω + D ω - E ω - F ω) :
    g * (∫ ω, (Z ω)^2 ∂μ) ≤ u+v := by
  have h₁ := hb.1.fun_add hc.1
  have h₂ := h₁.fun_add hd.1
  have h₃ := h₂.fun_add he.1
  have h₄ := h₃.fun_add hf.1
  have h := integral_mono_of_nonneg (ae_of_all μ fun ω => sq_nonneg (Z ω))
    ((ha.1.const_mul (6/5)).fun_add (h₄.const_mul 30))
    (ae_of_all μ fun ω => by dsimp only; rw [hz]; exact basic _ _ _ _ _ _)
  rw [integral_add (ha.1.const_mul _) (h₄.const_mul _),integral_const_mul,
    integral_const_mul,integral_add h₃ hf.1,integral_add h₂ he.1,
    integral_add h₁ hd.1,integral_add hb.1 hc.1] at h
  refine (mul_le_mul_of_nonneg_left h hg).trans ?_
  linarith only [ha.2,hb.2,hc.2,hd.2,he.2,hf.2,hu,hv]

end Six.MeanWindowLow
