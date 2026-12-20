import Six.RealStopScale
import Six.RealStopRows
import Six.EntranceRealSupport

/-! The entropy change at the last amplitude. A common constant can
account for normalization and for the divergence of the kept reading.
The density of the rescaled trial is computed from its original density. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory HeatBlocks Comparison Comparison.TwoRows Real
open scoped ENNReal

variable {κ E A Ω : Type} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → E} (o : Mixture.Observation μ D A)
    (e : OrthonormalBasis κ ℝ E) (row : κ → Bool)
    (k : Constants) (v : Reference) (f : Frame) (j : Row) (b : Heats)
    {δ : ℝ} (hv : Valid v δ)

def trial (w : Ω) := (o.side w, o.trial w)

def output (w : Ω) := (o.side w, √(2 * b.d) • o.trial w)

def unscaled (w : Ω) :=
  (o.side w, rootMap e (target k v b b.ell ∘ row) (o.trial w))

def phi (C : ℝ) :=
  o.trialEntropy + (∑ i, log (target k v b b.ell (row i))) - C

def psi (C : ℝ) :=
  2 * (∫ w, -log (pdf e (fun _ => 2 * b.d) o.g (output o b w)) ∂μ) - C

theorem positive (z : A × E) : 0 < o.g z := by
  obtain ⟨s,y⟩ := z
  rw [o.mixture]
  exact mul_pos (o.c_pos s) (Mixture.positive _ _)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
include hv in
theorem output_eq :
    output o b = scaled e (factor k v b ∘ row) ∘ unscaled o e row k v b := by
  funext w
  simp only [Function.comp_apply, output, scaled, unscaled, noise_map e row k v b hv]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem output_std :
    output o b = scaled e (fun _ => 2 * b.d) ∘ trial o := by
  funext w
  simp only [Function.comp_apply, output, scaled, trial, rootMap, FineRotation.diag_const]

theorem output_law {ρ : Measure A} (hν : o.ν = ρ.prod volume) :
    HasLaw (output o b)
      ((ρ.prod volume).withDensity
        (fun z => ENNReal.ofReal (pdf e (fun _ => 2 * b.d) o.g z))) μ := by
  have hr := o.replaced
  rw [hν] at hr
  rw [output_std o e b]
  exact law e _ (fun _ => noise_pos b) ρ o.gm hr

variable [IsProbabilityMeasure μ]

theorem output_entropy :
    Integrable (fun w => -log (pdf e (fun _ => 2 * b.d) o.g (output o b w))) μ ∧
    2 * (∫ w, -log (pdf e (fun _ => 2 * b.d) o.g (output o b w)) ∂μ) =
      o.trialEntropy + ∑ _i : κ, log (2 * b.d) := by
  rw [output_std o e b]
  exact entropy e (fun _ => 2 * b.d) (fun _ => noise_pos b) (Y := trial o)
    (g := o.g) (ae_of_all _ fun _ => positive o _) o.trial_int

include hv in
theorem hstop (hc : Counts row f j) (C : ℝ) :
    psi o e b C = phi o row k v b C +
      entropyShift k v f j b false + entropyShift k v f j b true := by
  rw [psi, (output_entropy o e b).2, standardized_shift row k v f j b hv hc, phi]
  ring

end Six.EntranceReal.Stop
