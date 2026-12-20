import Six.MeanDegradeTable
import Six.MeanDegradeEnergy
import Six.SyncComplement
import Six.TerminalPaths

/-! The terminal statistics of a paired experiment. The receiver's
own table gives its means and the conditional divergence of the low
reading. The other sender's experiment gives the high divergence and
the energy correction. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison Comparison.TwoRows
  FrameClean FrameBridge FrameLabel PilotCharge TerminalRows

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (U : Table t y d w (!j))
    (u : ℝ) (f : Frame) (i z : Row) (b : Heats) (m : Smoothing k b)

local notation "F" => design d w j x v
local notation "e" => U.disclosure.experiment
local notation "A" => highAxis d w (!j)

def observe (h : PilotCharge.Record x k (design d w j x v) T.s v i z) (o : Observation) :
    Observation :=
  { o with
    highEnergy := entranceEnergy e k v A b
    terminalInfo := terminalInfo x k F T.s h u b (frameScale x d w j v k b)
    hotLoss := hotLoss x d w j v k b T h
    highLoss := highLoss (original e k v A) b }

def reading (h : PilotCharge.Record x k (design d w j x v) T.s v i z) (o : Observation) :=
  TerminalRows.fill T u i z b h (observe T U u i z b h o)

/-- Only the initial heating and change of reference. -/
structure Start (k : Constants) (v : Reference) (f : Frame) (o : Observation) : Prop where
  heat : o.ψ₀ ≤ o.ψ + referenceError k v o
  κ_nonneg : 0 ≤ o.κ
  sine_nonneg : ∀ l, 0 ≤ o.sineSq l
  sine_le : ∀ l, o.sineSq l ≤ 1
  sine_sum : ∑ l, o.sineSq l = f.B
  moment_nonneg : ∀ l, 0 ≤ o.moment l

/-- Finite approximations in the synchronized estimate and the
change of amplitude. The latter can use the computed energy identity. -/
structure Inputs (k : Constants) (v : Reference) (f : Frame) (i z : Row)
    (b : Heats) (m : Smoothing k b) (o : Observation) where
  start : Start k v f o
  base : SyncComplement.Base
  margin : SyncComplement.Margin base
  accuracy : SyncComplement.Accuracy margin k.ε
  c : k.c = margin.c
  lam : k.lam = (exp 1)⁻¹-margin.c
  approx : SyncComplement.Approximation accuracy
    (o.ψ - (z.n+f.nE)*log (b.q+b.d) - b.q/(b.q+b.d)*(o.highEnergy/b.q-(z.n+f.nE)))
    (o.terminalInfo-o.pilotLoss) (v.p+k.θ) o.hotLoss (v.g*z.T+z.EL) o.covSq o.highLoss
  covariance : margin.C * o.covSq ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B))
  euler : o.highEnergy = terminalEnergy k v f z b false + terminalEnergy k v f z b true →
    Nonempty (PathWitness k v f i z b m o)

def Needed : Prop :=
  ∀ h : PilotCharge.Record x k (design d w j x v) T.s v i z, ∃ o : Observation,
    Nonempty (Inputs k v f i z b m (reading T U u i z b h o))

theorem path {δ : ℝ} (hv : Valid v δ) (hTD : i.TD = TD x d w j v b T)
    (hG : z.G = (e).G k v A)
    (hE : entranceEnergy e k v A b =
      terminalEnergy k v f z b false + terminalEnergy k v f z b true)
    (data : Needed T U u f i z b m) :
    TerminalRows.Path T u f i z b m := by
  intro h
  obtain ⟨o,⟨a⟩⟩ := data h
  let y := reading T U u i z b h o
  have hs := SyncComplement.comparison_limit k v f z b y a.accuracy
    a.c a.lam a.approx a.covariance
  refine ⟨observe T U u i z b h o,?_,a.euler hE⟩
  refine ⟨a.start.heat,a.start.κ_nonneg,a.start.sine_nonneg,a.start.sine_le,a.start.sine_sum,
    a.start.moment_nonneg,hs,?_,?_,table_info x d w j v k b T h u⟩
  · intro hn
    exact hG.trans_le (high_measured e k v A b hn)
  · intro hc ha hB hE'
    exact hTD.trans_le (hot_degrade x d w j v k b T h hv hc ha hB hE')

end Six.MeanDegrade
