import Six.MeanDegradeSetup
import Six.SyncJoinFinal

/-! The synchronized input for one receiver. The gain estimates
remaining in this implication concern finite residual paths. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison Comparison.TwoRows
  FrameClean FrameBridge FrameLabel PilotCharge TerminalRows SyncJoin SyncComplement
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (U : Table t y d w (!j))
    (u : ℝ) (f : Frame) (i z : Row) (b : Heats) (m : Smoothing k b)
    (h : PilotCharge.Record x k (design d w j x v) T.s v i z) (o : Observation)

local notation "F" => design d w j x v
local notation "e" => U.disclosure.experiment
local notation "A" => highAxis d w (!j)
local notation "μX" => source x k F T.s h
local notation "r" => frameScale x d w j v k b
local notation "X" => input x k F T.s r
local notation "L" => lowSet x d w j v
local notation "M" => selected x d w j v
local notation "R" => FramePilotRef.powerAt x d w j v (FramePilotRef.power d w j v)
local notation "J" => reading T U u i z b h o

variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (s : Setup (design d w j x v).dimK (design d w j x v).dimV)
    (Z : Ξ → Space ((design d w j x v).dimK + (design d w j x v).dimV)) (N : Ξ → Space (design d w j x v).dimK)
    (g : Fin (design d w j x v).dimK → ℝ)
    (φ : Space (design d w j x v).dimV ≃ₗᵢ[ℝ] Space (Fintype.card (Frames.active d w (!j) ⊕ Fin U.disclosure.experiment.dim)))
    {c : Base} {p : Margin c} (a : Accuracy p k.ε)

theorem matched {δ τ γ : ℝ} (hv : Valid v δ)
    (hs : ∀ l, AxisBound p (s.L l)) (hT : 0 < s.T) (hend : 1+b.ξend ≤ s.kStar p.lam)
    (hQ : s.P = fun l => (R) l+k.θ)
    (hz : Measurable Z) (hn : Measurable N) (hj : MemLp Z 2 ν)
    (hz₀ : ∫ ω, Z ω ∂ν = 0)
    (hu : 0 < τ) (hκ : 0 ≤ γ) (hg : ∀ l, 0 < g l) (hub : ∀ l, g l ≤ γ)
    (ht : s.t = fun l => g l+2*τ) (hc : γ/τ^2 ≤ p.c₀/8)
    (hw : ν.map (fun ω => ((sndMap (F).dimK (F).dimV) (Z ω),N ω)) = (ν.map ((sndMap (F).dimK (F).dimV) ∘ Z)).prod (HeatBlocks.gaussian (axes (F).dimK) g))
    (hf : s.beforeKL μX ν X Z N g ≠ ∞)
    (he : s.ResidualEstimates (μ := μX) (ν := ν) a (lowMap x F L M) (sideMap x F L M) X Z hs
      (v.p+k.θ) b.H) :
    Matched (ν := ν) T i z b h s Z N g a :=
  SyncJoin.comparison x k F T.s h r s b a (lowMap x F L M) (sideMap x F L M) Z N g
    hs t.θ_pos hT hend R (fun _ => FramePilotRef.power_nonneg d w j v hv _) hQ
    hz hn hj hz₀ hu hκ hg hub ht hc hw hf (add_pos hv.hp t.θ_pos) he

end Six.MeanDegrade
