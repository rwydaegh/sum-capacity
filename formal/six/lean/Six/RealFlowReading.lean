import Six.RealFlowInput
import Six.RealFlowCoupling
import Six.EntranceRealReading

/-! Assemble a receiver reading from two Gaussian experiments and a
coupling of the physical outputs. The data are the conditional residual
moments and a transport plan, with no derivative assumptions. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Comparison Comparison.TwoRows
open scoped RealInnerProductSpace

variable {ι J A L κ Ω Ω' Ξ E : Type} [Fintype ι] [Fintype J] [MeasurableSpace A]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    (a : Classes ι J L A) (k : Constants) (v : Reference) (f : Frame) (i j : Row) (b : Heats)
    (row : κ → Option Bool) (e : OrthonormalBasis κ ℝ E) (β₀ S₀ : κ → ℝ)
    (x : Input E μ) (y : Input E ρ)

local notation "γ" => stdGaussian E

/-- All of these identities refer to the untransported observation. -/
structure Residual (u : ℝ) (F Z : Family κ (μ.prod γ)) : Prop where
  regression : ∀ l, (∑ r ∈ univ.filter (fun r => row r = some l),
    ∫ w, F.val r w * component e μ (x.centers row e k v b β₀ u)
      (extend row S₀ (variance k v b u)) r w ∂μ.prod γ) =
    ∑ r ∈ univ.filter (fun r => row r = some l),
    ∫ w, (gaussianScore e μ (extend row S₀ (variance k v b u))).val r w *
      component e μ (x.centers row e k v b β₀ u) (extend row S₀ (variance k v b u)) r w ∂μ.prod γ
  centered : ∀ l, (∑ r ∈ univ.filter (fun r => row r = some l),
    ∫ w, F.val r w * ⟪e r,x.Q w.1⟫ ∂μ.prod γ) = 0
  response : ∀ l, (∑ r ∈ univ.filter (fun r => row r = some l),
    ∫ w, F.val r w * Z.val r w ∂μ.prod γ) = length f j l
  second : ∀ l, (∑ r ∈ univ.filter (fun r => row r = some l),
    ∫ w, Z.val r w^2 ∂μ.prod γ) = noiseExcess v i j l + length f j l * target k v b u l
  projected : ∀ l, (∑ r ∈ univ.filter (fun r => row r = some l),
    ∫ w, (F.val r w - (target k v b u l)⁻¹ * Z.val r w)^2 ∂μ.prod γ) =
    a.score k v b u l

/-- The marginal product laws are fixed. The coupling can vary with time. -/
structure Experiment (Ξ : Type) [MeasurableSpace Ξ] where
  ν : ℝ → Measure Ξ
  p : ℝ → Ξ → Ω × E
  q : ℝ → Ξ → Ω' × E
  actual : ∀ u, HasLaw (p u) (μ.prod γ) (ν u)
  replaced : ∀ u, HasLaw (q u) (ρ.prod γ) (ν u)
  F : ℝ → Family κ (μ.prod γ)
  Z : ℝ → Family κ (μ.prod γ)
  kept : ∀ r, row r = none → 0 < S₀ r
  count : ∀ l, ((univ.filter (fun r => row r = some l)).card : ℝ) = length f j l
  input : x.Power row e k v f j
  trial : y.Power row e k v f j
  residual : ∀ u ∈ Set.Icc b.ell 1,
    Residual a k v f i j b row e β₀ S₀ x u (F u) (Z u)
  transport : ∀ u ∈ Set.Icc b.ell (1-b.η₀),
    Transport row e (p u) (q u) (ν u)
      (x.centers row e k v b β₀ u) (y.centers row e k v b β₀ u) y.Q
      (extend row S₀ (variance k v b u)) (extend row S₀ (target k v b u))
      (target k v b u) (fun l => noiseExcess v i j l + length f j l * target k v b u l)
      (a.divergence k v b u)

namespace Experiment

variable {a k v f i j b row e β₀ S₀ x y}
    (c : Experiment a k v f i j b row e β₀ S₀ x y Ξ)
    (m : Smoothing k b) {δ : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)

def original (u : ℝ) :=
  (x.sample row e k v b β₀ S₀ (variance k v b) u (c.F u) (c.Z u)).scores row (c.actual u)

def trialScores (u : ℝ) :=
  (y.replacement row e k v b β₀ S₀ u).scores row (c.replaced u)

include m hv hg in
set_option maxHeartbeats 850000 in
omit [IsProbabilityMeasure ρ] in
theorem original_moments (u : ℝ) (hu : u ∈ Set.Icc b.ell 1) (l : Bool) :
    (c.original u l).Moments (base v l) (TwoRows.noise k v l) (length f j l)
      (target k v b u l) (noiseExcess v i j l) (signalExcess v j l) := by
  have r := c.residual u hu
  exact observed_moments e μ (x.measurable row e k v b β₀ u) x.iq
    (extend row S₀ (variance k v b u)) row (c.actual u) (c.F u) (c.Z u) l
    (base v l) (TwoRows.noise k v l) (length f j l) (target k v b u l)
    (noiseExcess v i j l) (signalExcess v j l)
    (fun r _ => extend_pos row c.kept (variance_pos k v b m hv hg hu) r)
    (r.regression l) (r.centered l) (r.response l) (r.second l) (x.power_prod row e k v f j c.input l)

include m hv hg in
set_option maxHeartbeats 850000 in
theorem replacement_moments (u : ℝ) (hu : u ∈ Set.Icc b.ell 1) (l : Bool) :
    (c.trialScores u l).Moments (base v l) (TwoRows.noise k v l) (length f j l)
      (target k v b u l) 0 (signalExcess v j l) :=
  trial_moments e ρ (y.measurable row e k v b β₀ u) y.iq
    (extend row S₀ (target k v b u)) row (c.replaced u) l
    (base v l) (TwoRows.noise k v l) (length f j l) (target k v b u l)
    (signalExcess v j l) (target_pos k v b m hv hg hu l)
    (fun r hr => by simp only [extend,hr]) (c.count l) (c.trial l)

include m hv hg in
set_option maxHeartbeats 850000 in
theorem replacement_normal (u : ℝ) (hu : u ∈ Set.Icc b.ell 1) (l : Bool) :
    (c.trialScores u l).F = (target k v b u l)⁻¹ • (c.trialScores u l).Z :=
  trial_normal e ρ (y.measurable row e k v b β₀ u) y.iq (extend row S₀ (target k v b u))
    row (c.replaced u) l (target k v b u l) (target_pos k v b m hv hg hu l)
    (fun r hr => by simp only [extend,hr])

set_option maxHeartbeats 1200000 in
/-- Both entropy derivatives in the reading follow from the input laws. -/
def reading : Reading a k v f i j b (fun u => Blocks κ (c.ν u)) where
  ψ := x.entropyCurve row e k v b β₀ S₀ (variance k v b)
  φ := y.entropyCurve row e k v b β₀ S₀ (target k v b)
  original := c.original
  trial := c.trialScores
  deriv u hu := actual_derivative row e μ k v b β₀ S₀ x.mx x.ix x.mq x.iq c.kept m hv hg hu
    (x.matches_sample row e k v b β₀ S₀ (variance k v b) u (c.F u) (c.Z u) (c.actual u))
  deriv_trial u hu := trial_derivative row e ρ k v b β₀ S₀ y.mx y.ix y.mq y.iq c.kept m hv hg
    (late_mem b hu) (y.matches_replacement row e k v b β₀ S₀ u (c.replaced u))
  actual := c.original_moments m hv hg
  projected u hu l := by
    have hh := (x.sample row e k v b β₀ S₀ (variance k v b) u (c.F u) (c.Z u)).relative
      row (c.actual u) l (target k v b u l)
    exact hh.trans ((c.residual u hu).projected l)
  normal u hu := c.replacement_moments m hv hg u (late_mem b hu)
  gaussian u hu := c.replacement_normal m hv hg u (late_mem b hu)
  coupling u hu := by
    have hu' := late_mem b hu
    exact RealFlow.coupling row e (c.actual u) (c.replaced u)
      (x.measurable row e k v b β₀ u) (x.lp row e k v b β₀ u)
      (extend_pos row c.kept (variance_pos k v b m hv hg hu'))
      (y.measurable row e k v b β₀ u) (y.lp row e k v b β₀ u)
      (extend_pos row c.kept (target_pos k v b m hv hg hu')) y.iq
      (B := target k v b u) (fun r _ hr => by simp only [extend,hr]) (c.transport u hu)

end Experiment
end Six.EntranceReal.RealFlow
