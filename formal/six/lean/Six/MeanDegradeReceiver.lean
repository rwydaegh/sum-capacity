import Six.MeanDegradeDrawn
import Six.MeanDegradeEntranceLaw

/-! Synchronize one receiver using its own posterior table and the
joint plan for the opposite word. The initial KL, its finiteness and
the two terminal losses are now computed from the same experiment. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real Comparison Comparison.TwoRows
  FrameClean FrameBridge FrameLabel PilotCharge TerminalRows SyncJoin SyncComplement PhasePrice
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (U : Table t y d w (!j))
    (u : ℝ) (f : Frame) (i z : Row) (b : Heats) (m : Smoothing k b)
    (h : PilotCharge.Record x k (design d w j x v) T.s v i z)

local notation "F" => design d w j x v
local notation "e" => U.disclosure.experiment
local notation "A" => highAxis d w (!j)
local notation "μX" => source x k F T.s h
local notation "r" => frameScale x d w j v k b
local notation "X" => input x k F T.s r
local notation "L" => lowSet x d w j v
local notation "M" => selected x d w j v
local notation "R" => FramePilotRef.powerAt x d w j v (FramePilotRef.power d w j v)
local notation "g" => noises d w j k v b
local notation "mx" => max (κ k v b) (v.g*CL v.p)
local notation "S" => slots d w j

variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (s : Setup (design d w j x v).dimK (design d w j x v).dimV)
    (Z : Ξ → Space ((design d w j x v).dimK + (design d w j x v).dimV))
    (D : Drawn d w j k v b z (original U.disclosure.experiment k v (highAxis d w (!j))) ν s Z)
    {c : Base} {p : Margin c} (a : Accuracy p k.ε)

def entrance :=
  exposed d w j k v b S μX ν X D.B D.W (covarianceOnly (s.cov ν Z))

local notation "O" => entrance T U i z b h s Z D
local notation "J" => reading T U u i z b h O

set_option maxHeartbeats 600000 in
theorem receiver {δ τ : ℝ} (hv : Valid v δ)
    (hc : k.c = p.c) (hl : k.lam = (exp 1)⁻¹-p.c)
    (ht : s.T = u) (hq : s.q = b.q) (hd : s.d = b.d)
    (hs : ∀ l, AxisBound p (s.L l)) (hT : 0 < s.T) (hend : 1+b.ξend ≤ s.kStar p.lam)
    (hQ : s.P = fun l => (R) l+k.θ)
    (hu : 0 < τ) (hvτ : s.t = fun l => (g) l+2*τ) (hτ : mx/τ^2 ≤ p.c₀/8)
    (hB : f.B = Frames.B d w) (hn : ((F).dimV : ℝ) = z.n + f.nE)
    (hcov : p.C * s.cov ν Z ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)))
    (he : (J).highEnergy = terminalEnergy k v f z b false + terminalEnergy k v f z b true →
      Nonempty (PathWitness k v f i z b m J))
    (hr : s.ResidualEstimates (μ := μX) (ν := ν) a (lowMap x F L M) (sideMap x F L M) X Z hs
      (v.p+k.θ) b.H) :
    Nonempty (Inputs k v f i z b m J) := by
  have hθ : k.θ < 1 := by linarith only [m.pilot_small]
  have hσ : MeasurePreserving (split S)
      (HeatBlocks.gaussian (axes (F).dimK) (fun l => s.P l+(g) l))
      ((normal (count d w j) (newVariance k v b)).prod (normal (lowSize d w) (KL v.g v.p+k.θ))) := by
    rw [hQ]
    exact pilot_ref d w j x k v b
  obtain ⟨hstart,hfin,hψ⟩ := entrance_law d w j k v b S μX ν X D.B D.W D.R s Z D.N g
    hv hθ (input_meas x k F T.s h r) D.bare_meas D.high_meas (input_lp x k F T.s h r)
    D.bare_lp hd D.high D.low D.fresh hσ f hB (covarianceOnly (s.cov ν Z))
  have ha := matched (ν := ν) T i z b h s Z D.N g a hv hs hT hend hQ
    D.meas D.noise_meas D.lp D.center hu ((κ_pos k v b hv).le.trans (le_max_left _ _))
    (fun l => (noise_bounds d w j k v b hv l).1)
    (fun l => (noise_bounds d w j k v b hv l).2) hvτ hτ D.product hfin hr
  exact inputs (ν := ν) T U u f i z b m h O s Z D.N g D.reindex a hc hl ht hq hd
    D.meas D.lp D.marginal hn D.power hψ rfl hstart hcov he ha

end Six.MeanDegrade
