import Letters.ClippedChannel
import Letters.ShiftLaw

/-! Transfer the clipping probability and discarded energy to the finite
alphabet of the second input. The representation may repeat values. -/
noncomputable section

namespace Letters.ClippedChannel.State

open MeasureTheory Real Comparison
open scoped Classical

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {K : ℕ} {a b : ℝ} (d : State E Ω K a b)

/-- The input in the units of the clipped atom, before clipping. -/
def original (s : ℝ) (z : E) := (s * √(d.n : ℝ)) • ((√(P K d.n))⁻¹ • z)

theorem original_eq (hK : 0 < K) (s : ℝ) (z : E) :
    d.original s z = (s / √(Q K d.n)) • z := by
  have hn := zero_lt_one.trans_le d.one
  have hq : 0 < Q K d.n := by unfold Q; positivity
  have hp : P K d.n = Q K d.n * d.n := by
    unfold P Q
    rw [← pow_succ, Nat.sub_add_cancel hK]
  rw [original, smul_smul, hp, sqrt_mul hq.le]
  congr 1
  field_simp

/-- Each changed atom costs one plus its original squared norm.
The finite sum has the same bound as the state-space integral. -/
theorem finite_cost {s : ℝ} (hs : |s| = 1) (hK : 200 ≤ K) (hd : Module.finrank ℝ E ≤ K)
    (hg : 1/4 ≤ a^2) (ha : a^2 < 1)
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (I : Ω → ι) (L : ι → E) (mI : Measurable I)
    (hB : ∀ᵐ ω ∂d.law, d.B ω = L (I ω)) :
    ∑ i, (d.law.map I).real {i} *
      (if d.atom s (L i) ≠ d.original s (L i) then 1 + ‖d.original s (L i)‖^2 else 0) ≤
      P K d.n ^ (-0.48 : ℝ) := by
  let D := {ω | d.atom s (d.B ω) ≠ d.original s (d.B ω)}
  let f := fun i => if d.atom s (L i) ≠ d.original s (L i)
    then 1 + ‖d.original s (L i)‖^2 else 0
  have hm : MeasurableSet D := by
    have hu : Measurable (fun ω => d.atom s (d.B ω)) :=
      ((measurable_cut _).comp d.mB).const_smul _
    have hv : Measurable (fun ω => d.original s (d.B ω)) :=
      (d.mB.const_smul _).const_smul _
    exact (measurableSet_eq_fun hu hv).compl
  have hf : Integrable f (d.law.map I) := Integrable.of_finite
  have he : (∫ ω, f (I ω) ∂d.law) = ∑ i, (d.law.map I).real {i} * f i := by
    rw [← integral_map mI.aemeasurable hf.aestronglyMeasurable, integral_fintype hf]
    rfl
  have hi : Integrable (fun ω => ‖d.original s (d.B ω)‖^2) d.law := by
    have hu : Integrable (fun i => ‖d.original s (L i)‖^2) (d.law.map I) :=
      Integrable.of_finite
    refine (hu.comp_measurable mI).congr ?_
    filter_upwards [hB] with ω ho
    simp [ho]
  have hi' : (∫ ω, f (I ω) ∂d.law) =
      ∫ ω in D, 1 + ‖d.original s (d.B ω)‖^2 ∂d.law := by
    rw [← integral_indicator hm]
    refine integral_congr_ae ?_
    filter_upwards [hB] with ω ho
    simp [f, Set.indicator, D, ho]
  rw [integral_add (integrable_const _) hi.integrableOn, setIntegral_const,
    smul_eq_mul, mul_one] at hi'
  exact (he.symm.trans hi').trans_le (d.cost hs hK hd hg ha)

end Letters.ClippedChannel.State
