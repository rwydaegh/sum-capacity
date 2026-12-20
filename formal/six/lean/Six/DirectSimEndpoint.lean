import Six.DirectSimFinish
import Six.DirectSimPartner

/-! The joint law for the minimizing weak transport plan. The warm
residual and its heat no longer occur in the law. -/
noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs
  Comparison FrameLabel Frames TerminalRows HeatBlocks HighShared PilotCharge WeakTransport
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    (μ : Measure (Space (Fintype.card (weak d w j)) ×
      Space (Fintype.card (parts d w (!j))))) [IsProbabilityMeasure μ]
    {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Z : Ω → Space (Fintype.card (weak d w j))}
    {W : Ω → Space (Fintype.card (parts d w (!j)))}
    {N : Ω → Space (Fintype.card (parts d w j))}
    {c r : ℝ}

local notation "l" => Fintype.card (weak d w j)
local notation "m" => Fintype.card (parts d w (!j))
local notation "F" => design d w j x v
local notation "t" => (b.d/2)

def endpoint :=
  (μ.prod ((weakExtra d w j v k b).prod (normal m b.d))).map (fun z => z.1 + z.2)

instance endpoint_probability : IsProbabilityMeasure (endpoint d w j v k b μ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.add measurable_snd).aemeasurable).mpr inferInstance

theorem partner_observation (hc : 0 ≤ c) (hq : 0 ≤ v.g*v.r+r)
    (he : c^2*(v.g*v.r+r) ≤ t)
    (hp : MeasurePreserving (fun ω => ((Z ω,W ω),N ω)) ρ (μ.prod (warmRef x F r))) :
    observation (ρ.prod (topup d w j x v k b c t r)) (fun z => Z z.1 + z.2.1.1)
      (fun z => W z.1 + warmNoise d w j c (N z.1) + z.2.1.2) t =
      endpoint d w j v k b μ := by
  have ht : 0 ≤ t := (half_pos (mul_pos (Real.exp_pos 1) b.η_pos)).le
  have hh := heated_pair (q := (F).dimV) (ν := warmRef x F r) (Z := Z) (W := W) (N := N) (g := warmNoise d w j c)
    ht ht hp (partner_noise d w j x v k b hc hq he)
  rw [add_halves] at hh
  exact hh

end Six.DirectSim
