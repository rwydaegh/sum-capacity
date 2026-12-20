import Six.ProductTransport
import Six.Talagrand

/-!
# Conditional Gaussian transport in finite dimension

The quantile map gives a measurable coupling in every fiber of a real
probability kernel. Tensorization then applies to dependent coordinates
and keeps the Gaussian partner independent of the original parameter.
-/

noncomputable section
namespace Six.Transport

open MeasureTheory ProbabilityTheory InformationTheory Talagrand
open scoped ENNReal ProbabilityTheory

/-- The increasing coupling works simultaneously for the whole family of
conditional laws, even on fibers with infinite divergence. -/
theorem gaussian_real :
    Bound (gaussianReal 0 1) (fun p => ENNReal.ofReal ((p.1 - p.2) ^ 2)) := by
  intro U _ θ _
  let γ := gaussianReal 0 1
  let f := fun z : U × ℝ => (T (θ z.1) z.2,z.2)
  have hf : Measurable f := (measurable_T θ).prodMk measurable_snd
  let κ := (Kernel.id ×ₖ Kernel.const U γ).map f
  have he (u : U) : κ u = γ.map (fun x => (T (θ u) x,x)) := by
    unfold κ
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  have hm (u : U) : Measurable (fun x => (T (θ u) x,x)) :=
    (mp (θ u)).measurable.prodMk measurable_id
  refine ⟨κ, Kernel.IsMarkovKernel.map _ hf, ?_, ?_, ?_⟩
  · intro u
    rw [he, Measure.map_map measurable_fst (hm u)]
    exact (mp (θ u)).map_eq
  · intro u
    rw [he, Measure.map_map measurable_snd (hm u)]
    exact Measure.map_id
  · intro u
    rw [he, lintegral_map (by fun_prop) (hm u)]
    exact cost (θ u)

/-- For any auxiliary variable, couple the conditional law of the whole
vector to the same product standard Gaussian at every value of the
auxiliary. The squared displacement is bounded by the doubled divergence. -/
theorem gaussian_pi (n : ℕ) :
    Bound (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      (fun p => ENNReal.ofReal (∑ i, (p.1 i - p.2 i) ^ 2)) :=
  Bound.pi n gaussian_real

end Six.Transport
