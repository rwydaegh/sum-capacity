import Six.RealStopPaid
import Six.EntranceRealVisible
import Six.EntranceRealPlace
import Six.RealFlowPhysical
import Six.MeanDegradeConditions
import Six.MeanDegradePower

/-! A measured sender pair supplies the full entrance witness at
one receiver. The refined posterior law is chosen once for the
whole interval and for all admissible terminal joinings. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameCov
  Comparison Comparison.TwoRows FrameLabel FrameClean FrameBridge
  Measured MeanDegrade SyncJoin
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw)
    {f : Frame} {i z : Row} {b : Heats} {δ a : ℝ}
    (u c₀ : ℝ) (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))
    (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀) (m : Smoothing k b)

local notation "G" => FrameLabel.design d w (!j) x v
local notation "L" => frameScale x d w (!j) v k b
local notation "X" => MeanDegrade.input x k G T.s L
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "W" => (T.disclosure.experiment.Ω × U.disclosure.experiment.Ω) × Space q
local notation "DrawSpace" => RealFlow.CoupledSpace W (Space n × Space n) n (Fintype.card (parts d w (!j)))
local notation "A" => highAxis d w j
local notation "e" => U.disclosure.experiment

include hv hg in
set_option maxHeartbeats 3200000 in
theorem bundled (ha : a^2 = v.g) (hsgn : c₀^2 = 1) (hgain : a = c₀ * √v.g)
    (hD : D.Matched)
    (hr : 8*t.r ≤ b.η₀) (hl : 1 ≤ m.late) (hδ : t.δ ≤ 1)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hw : 32*3/t.r ≤ t.W)
    (hw' : t.W ≤ m.warm) (hk : t.W*t.δ ≤ k.res)
    (hE : i.Dstar = T.star U a) (hB : i.eB = T.disclosure.residualPower (highAxis d w j))
    (hwarm : U.dev t.r ≤ t.W * Comparison.residual v z i)
    (hstart : StartBound x y d w (!j) k v a f i z)
    (hframe : f.B = Frames.B d w)
    (hB' : z.eB = U.disclosure.residualPower (highAxis d w (!j)))
    (hE₁ : i.mom.e = T.disclosure.residualPower (AngleTerminal.shared d w (!j)) - f.nE*(v.g*v.r))
    (hE₂ : z.mom.e = U.disclosure.residualPower (AngleTerminal.shared d w j) - f.nE*(v.g*v.r))
    (hnE : f.nE = Frames.nE d w)
    (hn : z.n = Fintype.card (Frames.active d w j))
    (hp : z.mom.p = (∑ l, axisPower y (A l)) - z.n*PhasePrice.P0 v.g v.s)
    (hπ : z.mom.pi = v.g*(∑ l, axisPower y ((e).shared l)) - f.nE*v.z) :
    EulerReady F T b f i z u m c₀ s := by
  obtain ⟨h⟩ := Measured.bundle T F a
  have hn' : z.n = ((if !j then Frames.n₁ d w else Frames.n₂ d w : ℕ) : ℝ) := by
    rw [hn,Fintype.card_coe,Frames.active_card]
    cases j <;> rfl
  have hb : i.eB = T.disclosure.residualPower (highAxis d w (!(!j))) := by
    cases j <;> exact hB
  refine paid_endpoint (Ξ := DrawSpace) D F u c₀ s h.both.refinement h.one.refinement hv hg m ha hsgn
    hr hl hδ hsmall hw hw' hk hE hB hwarm (h.initial _ hframe hB') (h.warm hframe hB')
    (h.visible_at b m hv hg ha) hstart ?_
  intro r
  have hy := replacement_power F b X c₀ x (input_meas x k G T.s r L) (input_lp x k G T.s r L)
    f z hv hsgn hn hp hπ hE₂
  exact RealFlow.physical_experiment h.both.refinement.full D F a b c₀ f i z r m hv hg hD
    hgain rfl rfl (h.count f z hnE hn') (h.power ha f i z hE₁ hE₂ hb) hy
    (fun u' hu => h.placed D b u' c₀ hgain hsgn m hv hg hu)

end Six.EntranceReal.Stop
