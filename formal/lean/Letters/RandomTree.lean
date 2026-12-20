import Letters.Sender
import Mathlib.Probability.HasLaw

/-! A superposition codebook for one channel block. Each common message
has its own label. A private message has one independent draw for each
possible label, and the encoder reads just the entry at the drawn label.
This realizes conditional sampling by a finite product measure. -/

noncomputable section
namespace Letters.Sender
open MeasureTheory ProbabilityTheory Entropy

variable {n : ℕ} (u : Sender n)

abbrev Tree (C P : Type) := C → u.W × (P → u.W → u.I)

def branchLaw (P : Type) [Fintype P] : Measure (u.W × (P → u.W → u.I)) :=
  u.r.dist.prod (Measure.pi (fun _ : P => Measure.pi (fun w => (u.q w).dist)))

instance branchLaw_probability (P : Type) [Fintype P] : IsProbabilityMeasure (u.branchLaw P) := by
  unfold branchLaw
  infer_instance

def treeLaw (C P : Type) [Fintype C] [Fintype P] : Measure (u.Tree C P) :=
  Measure.pi (fun _ : C => u.branchLaw P)

instance treeLaw_probability (C P : Type) [Fintype C] [Fintype P] :
    IsProbabilityMeasure (u.treeLaw C P) := by
  unfold treeLaw
  infer_instance

variable {C P : Type}

def entry (T : u.Tree C P) (c : C) (p : P) : u.W × u.I :=
  ((T c).1, (T c).2 p (T c).1)

section Finite

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [Finite A]
    [MeasurableSingletonClass A]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- For a finite source alphabet, arbitrary real-valued tests determine a law. -/
theorem preserving_of_tests {f : A → B}
    (h : ∀ g : B → ℝ, (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν) :
    MeasurePreserving f μ ν := by
  have hm := measurable_of_finite f
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (f ⁻¹' s) = ν.real s
  rw [← integral_indicator_one (hs.preimage hm), ← integral_indicator_one hs]
  refine Eq.trans ?_ (h (s.indicator 1))
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : f x ∈ s <;> simp [hx]

end Finite

variable [Fintype C] [Fintype P]

private theorem branch_preserving (p : P) :
    MeasurePreserving (fun b : u.W × (P → u.W → u.I) => (b.1, b.2 p b.1))
      (u.branchLaw P) u.joint.dist := by
  refine preserving_of_tests fun g => ?_
  rw [branchLaw, integral_prod _ (Integrable.of_finite), Law.integral_dist,
    Law.integral_dist, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h := (measurePreserving_eval (fun w => (u.q w).dist) w).comp
    (measurePreserving_eval (fun _ : P => Measure.pi (fun w => (u.q w).dist)) p)
  have he : (∫ x, g (w, x p w) ∂Measure.pi (fun _ : P => Measure.pi (fun w => (u.q w).dist))) =
      ∫ i, g (w,i) ∂(u.q w).dist :=
    h.hasLaw.integral_comp (measurable_of_finite (fun i => g (w,i))).aestronglyMeasurable
  rw [he, Law.integral_dist]
  simp only [joint, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The selected common label and private input have the sender's joint law. -/
theorem entry_preserving (c : C) (p : P) :
    MeasurePreserving (fun T => u.entry T c p) (u.treeLaw C P) u.joint.dist :=
  (u.branch_preserving p).comp (measurePreserving_eval (fun _ : C => u.branchLaw P) c)

end Letters.Sender
