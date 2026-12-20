import Six.OutputSecondReceiver
import Six.OutputSecondExperiment
import Six.OutputSecondCoupled

noncomputable section


namespace Six.OutputSecond
open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison FrameClean
  MeasureTheory InformationTheory PhasePrice Real ProbabilityTheory Innovation
open scoped ENNReal Classical

variable {n l r m : ℕ} {x y : Word n} {P Q : Space n →ₗ[ℝ] Space n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool} {v : Reference} {k : Constants}
    {t : Scales k v}
    (T : Table t x d w (!j)) (U : Table t y d w j) (a : ℝ)
    (b : Blocks x y d w j v l r m)
    {Ω Ξ Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Λ]
    [StandardBorelSpace Λ] [Nonempty Λ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {I : Ξ → x.I} {N : Ξ → Space l} {δ : ℝ}

variable {C : Ω → Λ} {O : Ω → Space r × Space m} {R Z G : Ω → Space m}
    {predict : Λ → Space m}

private theorem compose_bound {z f d e r p h u i j s l : ℝ}
    (h₁ : z ≤ f - d + e + r + p) (h₂ : e + r ≤ h + u + i + j + s + l) :
    z ≤ f - d + h + u + i + j + p + s + l := by
  linarith only [h₁,h₂]

set_option maxHeartbeats 260000 in
/-- The two remaining observations are conditioned on both parts of the
fresh pilot. The only other entropy cost is the measured information
between the clean observation and the joint disclosure. -/
theorem high_after_pilot (hv : Valid v δ) (hβα : v.β ≤ v.α) (hs : 6*√v.g ≤ k.θ)
    (ha : a^2 = v.g)
    (ho : MeasurePreserving O μ b.clean) (hd : Draw x ν I N k.θ)
    (hc : Measurable C) (hp : Measurable predict) (hr : Measurable R)
    (hr' : MemLp R 2 μ) (hp' : MemLp (predict ∘ C) 2 μ)
    (hz : MeasurePreserving Z μ (stdGaussian (Space m)))
    (hg : MeasurePreserving G μ (stdGaussian (Space m)))
    (hj : IndepFun R G μ) (hi : IndepFun (fun ω => (C ω,(O ω).1)) G μ)
    (he : ∀ ω, (O ω).2 = R ω + Z ω + predict (C ω))
    (hf : mi μ O C ≠ ∞)
    {A : ℝ} {f : Frame} {u : Row}
    (hrest : restEntropy b μ ν k a I N O C + 2 * (mi μ O C).toReal ≤
      T.info + (Frames.count d w (!j) j : ℝ) * log v.g +
      (cleanHigh y d w j v - givenLabel y d w j v U) +
      shared T U a + A + OutputError.rotation k v f u) :
    High (j := j) T U a (risk μ R Z G) A f u := by
  have hread := measured_reading (k := k) b μ ν hv hβα hs ha ho hd
  have h := experiment_of_reading (k := k) b μ ν hv hs ha ho hd hc hp hr
    hr' hp' hz hg hj hi he hf hread
  unfold High
  exact compose_bound h hrest

end Six.OutputSecond

