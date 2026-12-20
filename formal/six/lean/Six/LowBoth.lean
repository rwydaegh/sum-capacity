import Six.LowChange
import Six.WeakTransport

/-!
# The two transport estimates on one extension

The weak-block comparison may use a different probability space.
Only the joint law of the weak block and the heated observation must
agree. The minimizing plans need not coincide.
-/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  CostLow LowTransport WeakTransport

variable {l m n : ℕ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {L : Ω → Space l × Space n} {U : Ω → Space m}
    {v : Reference} {k : Constants} {f : Frame} {i j : Row}
    {q t M : ℝ} {Z X : Ξ → Space l} {W T : Ξ → Space n}

def weakError (v : Reference) (f : Frame) (i j : Row) :=
  j.G+v.g*(residual v i j+f.B+j.D)+v.g^2*j.T

theorem both (J : Joined μ L U q (1+v.p) (allowance v k f i j))
    (hZ : Measurable Z) (hX : Measurable X) (hW : Measurable W) (hT : Measurable T)
    (hg : 0 ≤ v.g) (hq : 0 < q) (ht : 0 < t)
    (hlaw : μ.map L = observation ν Z W t)
    {γ : Measure ((Space l × Space n) × Space l)} [IsProbabilityMeasure γ]
    (hp : LowTransport.Plan (ν.map (fun ω => (X ω,T ω))) (normal l q) γ)
    (hi : Integrable (fun z => ‖z.1.1-z.2‖^2) γ)
    (hc : cost γ ≤ (v.s+v.g+v.t)*i.D)
    (hzx : Integrable (fun ω => ‖Z ω-X ω‖^2) ν)
    (hwt : Integrable (fun ω => ‖W ω-T ω‖^2) ν)
    (herr : (∫ ω, ‖Z ω-X ω‖^2 ∂ν) + (∫ ω, ‖W ω-T ω‖^2 ∂ν) ≤ M*weakError v f i j)
    (hM : 2*(1+k.ε⁻¹)*(1+q/t)*M ≤ k.weak)
    (hj : 0 ≤ j.T)
    (hcost : i.T = cost (J.law.map (projection L)))
    (hlow : i.EL = v.g * (∫ z, ‖U z.1.1 - z.1.2‖^2 ∂J.law)) :
    Transport k v f i j := by
  refine ⟨hlow.trans_le (J.scaled hg), ?_⟩
  obtain ⟨π,hπ,he⟩ := WeakTransport.glue hZ hX hW hT hq ht k.ε_pos hp hi hc hzx hwt herr
  rw [← hlaw] at hπ
  have hn : 0 ≤ weakError v f i j := by
    unfold weakError Comparison.residual
    have := i.heB
    have := j.heB
    have := i.hDstar
    have := j.hDstar
    have := j.hG
    have := j.hD
    have := f.hB
    positivity
  refine hcost.trans_le ((J.plan.minimal π hπ.prob hπ.toPlan).trans (he.trans ?_))
  rw [← mul_assoc (1+k.ε), ← mul_assoc _ M]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hM hn)

end Six.TerminalRows
