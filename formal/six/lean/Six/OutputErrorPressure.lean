import Six.OutputErrorReference
import Six.OutputErrorMoments
import Six.OutputErrorSlope

/-! # A conditional entropy drop on an interval of Gaussian heats

The additive Gaussian entropy constant cancels from the difference.
The estimate uses the supporting slopes of the relative loss and
holds with the actual conditional score averaged over the labels.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Topology

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    {X : Ω → E} {p a b t : ℝ} (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν))

local notation "A" => coord e (latent_lp ν K hi)
local notation "Z" => coord e (noise_lp ν K)

def pilotLoss (hi : MemLp X 2 (K ∘ₘ ν)) (p t : ℝ) :=
  referenceTerms p (‖Z‖^2) (‖coord e (latent_lp ν K hi)‖^2) t -
    amplitudeEntropy ν K X (inverseDev t)

def pilotFisher (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) (p t : ℝ) :=
  let S := coord e (mixed_lp ν K (fun x => inverseDev t • X x) (hX.const_smul _))
  ‖relativeScore p t S (coord e (latent_lp ν K hi)) Z‖^2

include hX in
theorem loss_continuous (hp : 0 ≤ p) (ht : 0 < t) :
    ContinuousAt (pilotLoss e ν K hi p) t :=
  (terms_deriv hp ht (‖Z‖^2) (‖A‖^2)).continuousAt.sub
    ((amp_continuous ν K hX hi).continuousAt.comp (dev_deriv ht).continuousAt)

set_option maxHeartbeats 600000 in
theorem loss_slope (hp : 0 ≤ p) (ht : 0 < t) (I : Set ℝ) :
    Supported I (pilotLoss e ν K hi p) t (-pilotFisher e ν K hX hi p t) := by
  let s := inverseDev t
  let S := coord e (mixed_lp ν K (fun x => s • X x) (hX.const_smul s))
  let D (u) := inverseDev u - s
  let F (u) := referenceTerms p (‖Z‖^2) (‖A‖^2) u -
    (2*D u*⟪S,A⟫ + ‖A‖^2*(D u)^2)
  have he : D t = 0 := sub_self _
  have hd : HasDerivAt D (-(1/(2*t))*s) t := (dev_deriv ht).sub_const s
  have hh : HasDerivAt F (-pilotFisher e ν K hX hi p t) t := by
    refine ((terms_deriv hp ht (‖Z‖^2) (‖A‖^2)).sub
      (((hd.const_mul 2).mul_const ⟪S,A⟫).add ((hd.pow 2).const_mul (‖A‖^2)))).congr_deriv ?_
    have hf := score_expansion hp ht (latent_orthogonal e ν K hi)
      (test_output e ν K hX hi s) (test_score e ν K (X := fun x => s • X x) (hX.const_smul s))
    change _ = -‖relativeScore p t S A Z‖^2
    rw [show ‖relativeScore p t S A Z‖^2 = _ from hf]
    simp only [he,Nat.reduceSub,pow_one,mul_zero,zero_mul,add_zero]
    unfold s
    ring
  refine ⟨F,hh,fun u _ => ?_⟩
  have hh' : amplitudeEntropy ν K X (inverseDev u) - amplitudeEntropy ν K X s ≤
      2*D u*⟪S,A⟫ + ‖A‖^2*(D u)^2 := amp_support e ν K hX hi s _
  unfold F pilotLoss
  rw [he]
  change amplitudeEntropy ν K X (inverseDev u) - amplitudeEntropy ν K X (inverseDev t) ≤ _ at hh'
  linarith only [hh']

theorem loss_drop (hp : 0 ≤ p) (ha : 0 < a) (hab : a ≤ b)
    (hm : AntitoneOn (pilotFisher e ν K hX hi p) (Icc a b)) :
    (b-a)*pilotFisher e ν K hX hi p b ≤ pilotLoss e ν K hi p a-pilotLoss e ν K hi p b ∧
    pilotLoss e ν K hi p a-pilotLoss e ν K hi p b ≤ (b-a)*pilotFisher e ν K hX hi p a :=
  supported_heat hab
    (fun _ ht => (loss_continuous e ν K hX hi hp (ha.trans_le ht.1)).continuousWithinAt)
    (fun _ ht => loss_slope e ν K hX hi hp (ha.trans_le ht.1) _) hm

end Six.OutputError
