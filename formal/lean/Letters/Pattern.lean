import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Measurability in an external parameter of the entropy of a finite
conditional law. Versions of conditional expectations need agree only
almost everywhere for each fixed parameter. -/
noncomputable section

namespace Letters.Pattern
open MeasureTheory ProbabilityTheory

variable {Ω T ι : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace T] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem conditional_integral (hm : m ≤ mΩ) (p : ι → T → Ω → ℝ)
    (hp : ∀ i, Measurable (Function.uncurry (p i)))
    (hi : ∀ i t, Integrable (p i t) μ) :
    Measurable fun t => ∫ ω, ∑ i, (μ[p i t | m]) ω * Real.log ((μ[p i t | m]) ω) ∂μ := by
  let K : Kernel (T × Ω) Ω := (condExpKernel μ m).comap Prod.snd
    ((measurable_id'' hm).comp measurable_snd)
  let r (i : ι) (u : T × Ω) := ∫ z, p i u.1 z ∂K u
  have hr (i : ι) : Measurable (r i) := by
    have hh : Measurable (fun v : (T × Ω) × Ω => p i v.1.1 v.2) :=
      (hp i).comp (measurable_fst.fst.prodMk measurable_snd)
    exact (hh.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have he (t : T) : ∀ᵐ ω ∂μ, ∀ i, (μ[p i t | m]) ω = r i (t,ω) := by
    rw [ae_all_iff]
    intro i
    exact condExp_ae_eq_integral_condExpKernel hm (hi i t)
  have heq : (fun t => ∫ ω, ∑ i, (μ[p i t | m]) ω * Real.log ((μ[p i t | m]) ω) ∂μ) =
      fun t => ∫ ω, ∑ i, r i (t,ω) * Real.log (r i (t,ω)) ∂μ := by
    funext t
    apply integral_congr_ae
    filter_upwards [he t] with ω h
    simp_rw [h]
  rw [heq]
  have hs : Measurable (fun u : T × Ω => ∑ i, r i u * Real.log (r i u)) :=
    Finset.measurable_sum _ fun i _ => (hr i).mul (hr i).log
  exact (hs.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem entropy_change (hm : m ≤ mΩ) (p : ι → T → Ω → ℝ)
    (hp : ∀ i, Measurable (Function.uncurry (p i)))
    (hn : ∀ i t ω, 0 ≤ p i t ω) (hs : ∀ t ω, ∑ i, p i t ω = 1) :
    Measurable fun t =>
      (∫ ω, ∑ i, p i t ω * Real.log (p i t ω) ∂μ) -
      (∫ ω, ∑ i, (μ[p i t | m]) ω * Real.log ((μ[p i t | m]) ω) ∂μ) := by
  have hi (i : ι) (t : T) : Integrable (p i t) μ := by
    refine (integrable_const (1:ℝ)).mono'
      ((hp i).comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hn i t ω)]
    exact (Finset.single_le_sum (f := fun j => p j t ω)
      (fun j _ => hn j t ω) (Finset.mem_univ i)).trans_eq (hs t ω)
  have h : Measurable (fun u : T × Ω => ∑ i, p i u.1 u.2 * Real.log (p i u.1 u.2)) :=
    Finset.measurable_sum _ fun i _ => (hp i).mul (hp i).log
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sub (conditional_integral hm p hp hi)

end Letters.Pattern
