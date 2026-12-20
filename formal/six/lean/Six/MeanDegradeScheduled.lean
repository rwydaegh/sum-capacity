import Six.MeanDegradeConditions
import Six.HighExtend
import Six.HighSetup
import Six.MeanCovResidualApply

/-! A common schedule for both receiver comparisons. The terminal
price, initial heat, covariance and axis estimates follow from the
choice of constants and the measured geometry. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean CrossWeak
  TerminalRows SyncJoin SyncComplement FrameParameters
open scoped ENNReal Classical RealInnerProductSpace

variable {B R : ℝ} {C : Setup.Calibration B R} (u : Setup.Schedule C)
    (q : u.Price) (a : Choice (u.data q)) {δ : ℝ} {v : Reference}
    (hv : Valid v δ) (hg : v.g < a.r/6)
    (lim : Limits a.k v a.b u.M (min u.δ u.T) C.margin)
    {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table (a.scales hv hg) x d w j} (D : T.PilotDraw)
    (U : Table (a.scales hv hg) y d w (!j))
    (f : Frame) (i z : Row) (c₀ : ℝ)

local notation "s" => clocks u d w (!j) y hv lim
local notation "fit" => clocks_fit u d w (!j) y hv lim a.width
local notation "F" => design d w (!j) y v
local notation "e" => T.disclosure.experiment

set_option maxHeartbeats 1300000 in
theorem scheduled (hsgn : c₀^2 = 1)
    (H : MeanCov.Side x d w j a.k v f)
    (hx : FrameCov.Bounds x v.g (MeanCov.lowProj d w j))
    (hcap : ∀ l, ⟪l,FrameCov.sigma x v.g l⟫ ≤ 8*‖l‖^2)
    (hb : z.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hn : ((F).dimV : ℝ) = z.n + f.nE)
    (hTD : i.TD = TD y d w (!j) v a.b U) (hG : z.G = (e).G a.k v (highAxis d w j))
    (hE : entranceEnergy e a.k v (highAxis d w j) a.b =
      terminalEnergy a.k v f z a.b false + terminalEnergy a.k v f z a.b true)
    (hcost : z.T = D.cost a.b)
    (hEL : z.EL = v.g*(1+v.p)*TerminalRows.allowance v a.k f z i)
    (he : EulerReady D U a.b f i z u.T a.m c₀ s)
    (hr : SyncReady D U a.b f i z c₀ s C (fit).bounded) :
    D.Joined a.b f z i → TerminalRows.Path U u.T f i z a.b a.m := by
  have hδ : (a.scales hv hg).δ ≤ 1 := a.hδ'.le.trans (by norm_num)
  have hc : 768*C.margin.C ≤ a.k.C₁ := a.fixed.2.1.symm.le
  have hε : C.ε = a.k.ε := a.gap.symm
  have hend : 1+a.b.ξend ≤ (s).kStar C.margin.lam := by
    rw [a.fixed.2.2.2.1]
    exact (fit).test.ending.le
  refine paid_path D U a.b f i z u.T a.m c₀ s (adjust C.accuracy hε) hv hsgn
    a.fixed.1 a.fixed.2.2.1 rfl rfl rfl (fit).bounded u.hT hend rfl
    lim.warm rfl lim.cost H.width_eq hn hTD hG hE hcost hEL ?_ he ?_
  · intro J
    exact MeanCov.physical_priced D a.b J s hv hδ rfl hb H C.margin hc
  · exact window_estimates D U a.b f i z c₀ s C (fit).bounded hv hsgn lim.small
      hδ hx hcap (fit).floor rfl hε hr

end Six.MeanDegrade
