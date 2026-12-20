import Six.OutputErrorRead
import Six.OutputErrorFrameScore
import Six.OutputAxesDifference
import Six.HighOutputFacts
import Six.OutputSecondBind

/-! # The amplitude cost at the physical output

The label on the direct sender gives a centered residual. The
interferer's original pilot, private observation and noisy mean have
the joint law used to compute the pilot score. Reordering the
retained data and whitening the active coordinates therefore gives
the stated bound on the actual conditional entropy increment.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison Frames FrameLabel FrameClean OutputSecond OutputSecond.Canonical
  Six.OutputError.Gaussian FineRotation PhasePrice FrameBridge
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d₀ : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d₀ (width k v.g) (!j)) (U : Table t y d₀ (width k v.g) j)
    (a : ℝ) (f : Frame) (i z : Row) (u : ℝ)
    (hv : Valid v (1/100)) (h : Facts T U a f i z u)

local notation "ww" => width k v.g
local notation "F" => design d₀ ww (!j) x v
local notation "G" => design d₀ ww j y v
local notation "S" => activeSet y d₀ ww j v
local notation "b" => MeanDegrade.count d₀ ww j
local notation "r" => Fintype.card (parts d₀ ww (!j))
local notation "m" => dimA x d₀ ww (!j) v
local notation "e" => restBasis d₀ ww j
local notation "R" => primeArrange y d₀ ww j v
local notation "D" => d v.g
local notation "τ" => (1-k.θ)
local notation "w₀" => (1+t.ξ/4)
local notation "ρ" => Measure.prod (Pilot.cleanLaw y k G U.s h.right S) (stdGaussian (Space (PilotCharge.Design.dimV G)))
local notation "ν" => hotJoint x k F T.s h.left
local notation "μ" => sample y k G U.s h.right S b
local notation "Ω" => State y G S b
local notation "O" => OutputSecond.Canonical.observed x y d₀ ww j v k
local notation "C₀" => data y k G U.s S R D t.ξ
local notation "M₀" => (fun l₀ => Prod.fst ((restSplit d₀ ww j) (tagMean x k F T.s l₀)))
local notation "K" => scoreRate (k.θ+u) t.ξ k.res
local notation "Δ" => OutputSecond.increment (j := j) T a μ C₀ O M₀
local notation "p" => P0 v.g v.s
local notation "X" => (Pilot.cleanHigh y k G S ∘ (@Prod.fst (Pilot.CleanState y G S) (Space (PilotCharge.Design.dimV G))))
local notation "Z" => record y d₀ ww j v k U.s t.ξ
local notation "H" => raw y d₀ ww j v
local notation "A" => aid y d₀ ww j v t.ξ
local notation "B" => reconstruct x y d₀ ww j v t.ξ
local notation "L" => kept x y d₀ ww j v a
local notation "J" => directResidual x d₀ ww j v k T.s a

include hv in
set_option maxHeartbeats 950000 in
theorem real_increment :
    v.a * Δ ≤ amplitude v f i z (6*((√K+3)+2)) (bSq d₀ ww) (weight v (bSq d₀ ww)) := by
  let : Nonempty (Fin (G).count) := Label.nonempty_of_law (prior y k G 0)
  let : Nonempty (Fin (F).count) := Label.nonempty_of_law (prior x k F 0)
  have hk := scoreRate_nonneg h.hu' t.ξ_pos k.res_nonneg
  have ht := sub_pos.mpr (show k.θ < 1 by linarith only [h.hθ])
  have hs := (Pilot.frame_score y k d₀ ww j U.s h.right hv t.θ_pos h.hu_pos h.hu'
    t.ξ_pos t.ξ_small h.hx h.hJ h.hD h.hres h.hR).1
  obtain ⟨ho,hn,hd⟩ := OutputSecond.Canonical.correction_energy y d₀ ww j v k U.s h.right S t.ξ
    t.ξ_pos t.ξ_small h.hB (h.opposite.trans U.measured.2)
  have hB : i.eB = ∫ y₀, partEnergy x k F T.s (FrameCleanRef.shared d₀ ww (!j))ᶜ y₀
      ∂PilotCharge.law x k F := by
    have hu := T.measured.2
    rw [Bool.not_not] at hu
    exact h.direct.trans hu
  have he := direct_cost x d₀ ww j v k T.s h.left h.ha hB
  have hr := direct_zero x d₀ ww j v k T.s h.left a
  have hC : p+k.θ+τ = PhasePrice.C v.g v.s := by unfold PhasePrice.C; ring
  have hx : Measurable X := (Pilot.clean_high_meas y k G S).comp measurable_fst
  have hy : MemLp X 2 ρ := (Pilot.clean_high_lp y k G U.s h.right S).comp_fst _
  have hz := record_meas y d₀ ww j v k U.s t.ξ h.right
  have hz' := reported_meas x y d₀ ww j v k U.s a t.ξ h.right
  have hu := incoming_meas x y d₀ ww j v k
  have hv' := perturbed_meas x y d₀ ww j v k T.s a h.left
  have hg := product_amplitude d₀ ww j e ρ ν R X Z H J L B A detach
    (v := v) (i := i) (j := z) (f := f) (p₀ := p+k.θ) («τ» := τ)
    hv ht hk hC hx hz (raw_meas y d₀ ww j v) (direct_meas x d₀ ww j v k T.s h.left a)
    (kept_meas x y d₀ ww j v a) (reconstruct_meas x y d₀ ww j v t.ξ)
    (aid_meas y d₀ ww j v t.ξ) hy ho (direct_lp x d₀ ww j v k T.s h.left a) hn
    (fun _ => rfl) hs hd he hr hz' hu hv'
    (incoming_eq x y d₀ ww j v k U.s t.ξ)
    (perturbed_eq x y d₀ ww j v k T.s a)
    (reported_eq x y d₀ ww j v k U.s a t.ξ)
  exact hg

end Six.OutputError.Reading
