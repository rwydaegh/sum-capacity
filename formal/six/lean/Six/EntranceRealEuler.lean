import Six.EntranceRealEulerData
import Six.RealStopBundled
import Six.MeanDegradeScheduledPair
import Six.HighFeasible

/-! The two signs are independent. Each receiver uses the opposite
sender's refreshed reading and its own matched pilot, both evaluated
on the single pair of measured rows chosen before synchronization. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameCov Frames
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean CrossWeak
  TerminalRows SyncJoin SyncComplement FrameParameters EntranceReal
open scoped ENNReal Classical RealInnerProductSpace

variable {B₀ R : ℝ} {C : Setup.Calibration B₀ R} (u : Setup.Schedule C)
    (q : u.Price) (a : Choice (u.data q)) {δ : ℝ} {v : Reference}
    (hv : Valid v δ) (hg : v.g < a.r/6) (ready : u.Ready q a v)
    {n : ℕ} (x y : Word n)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (a₁ a₂ : ℝ) (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (T : Table (a.scales hv hg) x d (width a.k v.g) false)
    (U : Table (a.scales hv hg) y d (width a.k v.g) true)
    (A : T.PilotDraw) (B : U.PilotDraw) (i j : Row)

local notation "w" => width a.k v.g
local notation "f" => common x y a.k v d
local notation "s₁" => clocks u d w false x hv ready.limit
local notation "s₂" => clocks u d w true y hv ready.limit
local notation "r₁" => read₁ x y a.k v d hv a₁ T U a.b u.T u.hT.le (pilot_lt a) i
local notation "r₂" => read₂ x y a.k v d hv a₂ T U a.b u.T u.hT.le (pilot_lt a) j
local notation "c₁" => (a₁/√v.g)
local notation "c₂" => (a₂/√v.g)

include ha₁ ha₂ in
set_option maxHeartbeats 1500000 in
theorem euler_pair (hsmall : 64*3*v.g ≤ a.δ*a.r) (hA : A.Matched) (hB : B.Matched) :
    EulerReady B T a.b f r₁ r₂ u.T a.m c₁ s₁ ∧
    EulerReady A U a.b f r₂ r₁ u.T a.m c₂ s₂ := by
  have hδ : (a.scales hv hg).δ ≤ 1 := a.hδ'.le.trans (by norm_num)
  have hn := (sqrt_pos.mpr hv.hg).ne'
  obtain ⟨l,r⟩ := Measured.rows x y a.k v d hv a₁ a₂ T U a.b u.T u.hT.le
    (pilot_lt a) i j ha₁ ha₂
  obtain ⟨hl,hr⟩ := Measured.deviations x y a.k v d hv a₁ a₂ T U a.b u.T u.hT.le
    (pilot_lt a) i j ha₁ ha₂ hδ a.unit a.decay hsmall a.shared
  constructor
  · exact Stop.bundled A B u.T c₁ s₁ hv ready.coarse a.m ha₁ (gain_sign hv ha₁)
      (div_mul_cancel₀ a₁ hn).symm hA ready.scale ready.late hδ hsmall a.shared le_rfl a.decay
      l.loss l.direct hr l.start l.planes l.opposite l.shared₁ l.shared₂ l.count l.axes l.power l.common
  · exact Stop.bundled B A u.T c₂ s₂ hv ready.coarse a.m ha₂ (gain_sign hv ha₂)
      (div_mul_cancel₀ a₂ hn).symm hB ready.scale ready.late hδ hsmall a.shared le_rfl a.decay
      r.loss r.direct hl r.start r.planes r.opposite r.shared₁ r.shared₂ r.count r.axes r.power r.common

end Six.MeanDegrade
