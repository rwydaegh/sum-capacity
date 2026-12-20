import Six.OutputErrorPrecision
import Six.OutputErrorBest
import Six.OutputErrorConditional
import Six.OutputErrorCoordinates

/-! # A predictor using the disclosed reading

The estimate depends only on the side observation and the noisy
class mean. The bound concerns the actual mean square error under
their joint law. A measure-preserving map lets the original code
and its auxiliary observations share one sample space.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {α β κ Ω : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
    [Fintype κ] {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n))
    (ν : Measure β) [IsProbabilityMeasure ν] (K : Kernel β α) [IsMarkovKernel K]
    {X : α → Space n}

local notation "E" => Space n
local notation "P" => experiment ν K E

def estimate (X : α → E) (s : ℝ) (z : β × E) := best (K z.1) X s z.2

theorem estimate_meas (hX : Measurable X) (s : ℝ) : Measurable (estimate K X s) :=
  (measurable_snd.sub (mixed_meas K _ (hX.const_smul s))).const_smul s⁻¹

def trial (X : α → E) (s : ℝ) := estimate K X s ∘ view (fun x => s • X x)

theorem trial_lp (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) (s : ℝ) :
    MemLp (trial K X s) 2 P := by
  have hh : MemLp (fun z : β × α × E => s • X z.2.1 + z.2.2) 2 P :=
    ((latent_lp ν K hi).const_smul s).add (noise_lp ν K)
  exact (hh.sub (mixed_lp ν K _ (hX.const_smul s))).const_smul s⁻¹

variable [StandardBorelSpace α] [Nonempty α]

theorem estimator_gap {M ξ : ℝ} (hX : Measurable X) (hM : ∀ a, ‖X a‖ ≤ M)
    (hξ : 0 < ξ) :
    gap ξ * (∫ z, ‖trial K X (√(1+ξ/4))⁻¹ z - X z.2.1‖^2 ∂P) ≤
      (∫ y, reading e (K y) X (1+ξ/4) ∂ν) -
      ∫ y, reading e (K y) X (1+3*ξ/4) ∂ν := by
  let u := (√(1+ξ/4))⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hi : MemLp X 2 (K ∘ₘ ν) :=
    MemLp.of_bound hX.aestronglyMeasurable M (ae_of_all _ hM)
  have hl : Integrable (fun z => ‖trial K X u z - X z.2.1‖^2) P :=
    ((trial_lp ν K hX hi u).sub (latent_lp ν K hi)).norm.integrable_sq
  have he : (∫ z, ‖trial K X u z - X z.2.1‖^2 ∂P) = ∫ y, least (K y) X u ∂ν := by
    unfold experiment at hl ⊢
    rw [Measure.integral_compProd hl]
    simp only [Kernel.prod_apply,Kernel.const_apply]
    rfl
  have hj : Integrable (fun y => least (K y) X u) ν := by
    unfold experiment at hl
    have hh := slice_int hl
    simp only [Kernel.prod_apply,Kernel.const_apply] at hh
    exact hh
  rw [show (√(1+ξ/4))⁻¹ = u from rfl,he]
  refine conditional_gap e K ν hX hM hξ hj (ae_of_all _ fun y => ?_)
  exact least_floor (K y) hX
    (MemLp.of_bound hX.aestronglyMeasurable M (ae_of_all _ hM)) hu

theorem transported_error {F A : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace A] (b : OrthonormalBasis κ ℝ F) {V Y : A → F}
    {ρ : Measure A} {μ : Measure Ω} {T : Ω → A} (h : MeasurePreserving T μ ρ)
    (hv : MemLp V 2 ρ) (hy : MemLp Y 2 ρ) :
    ‖coord b (hv.comp_measurePreserving h) - coord b (hy.comp_measurePreserving h)‖^2 =
      ∫ z, ‖Y z-V z‖^2 ∂ρ := by
  rw [norm_sub_rev,← coord_sub b (hy.comp_measurePreserving h) (hv.comp_measurePreserving h),
    coord_energy]
  exact h.hasLaw.integral_comp (hy.sub hv).norm.integrable_sq.aestronglyMeasurable

end Six.OutputError
