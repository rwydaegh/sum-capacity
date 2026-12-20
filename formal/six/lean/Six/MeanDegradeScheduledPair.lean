import Six.MeanDegradeScheduled
import Six.MeanDegradeFrame
import Six.HighSeed

/-! The two signed receivers, on the same measurement and with
the same time interval. No independent choice of a frame, weak
cost or covariance price remains at either receiver. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameCov Frames
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean CrossWeak
  TerminalRows SyncJoin SyncComplement FrameParameters
open scoped ENNReal Classical RealInnerProductSpace

theorem gain_sign {v : Reference} {δ a : ℝ} (hv : Valid v δ) (h : a^2 = v.g) :
    (a/√v.g)^2 = 1 := by rw [div_pow,h,sq_sqrt hv.hg.le,div_self hv.hg.ne']

variable {B₀ R : ℝ} {C : Setup.Calibration B₀ R} (u : Setup.Schedule C)
    (q : u.Price) (a : Choice (u.data q)) {δ : ℝ} {v : Reference}
    (hv : Valid v δ) (hg : v.g < a.r/6)
    (lim : Limits a.k v a.b u.M (min u.δ u.T) C.margin)
    {n : ℕ} (x y : Word n)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (hc : Capped v.g 8 x y) (hw : width a.k v.g ≤ 1/32)
    (a₁ a₂ : ℝ) (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (T : Table (a.scales hv hg) x d (width a.k v.g) false)
    (U : Table (a.scales hv hg) y d (width a.k v.g) true)
    (A : T.PilotDraw) (B : U.PilotDraw) (i j : Row)

local notation "w" => width a.k v.g
local notation "f" => common x y a.k v d
local notation "s₁" => clocks u d w false x hv lim
local notation "s₂" => clocks u d w true y hv lim
local notation "fit₁" => clocks_fit u d w false x hv lim a.width
local notation "fit₂" => clocks_fit u d w true y hv lim a.width
local notation "r₁" => read₁ x y a.k v d hv a₁ T U a.b u.T u.hT.le (pilot_lt a) i
local notation "r₂" => read₂ x y a.k v d hv a₂ T U a.b u.T u.hT.le (pilot_lt a) j
local notation "c₁" => (a₁/√v.g)
local notation "c₂" => (a₂/√v.g)

include hc hw ha₁ ha₂ in
set_option maxHeartbeats 2400000 in
theorem scheduled_pair
    (ht₁ : (r₁).T = A.cost a.b) (ht₂ : (r₂).T = B.cost a.b)
    (he₁ : (r₁).EL = v.g*(1+v.p)*TerminalRows.allowance v a.k f r₁ r₂)
    (he₂ : (r₂).EL = v.g*(1+v.p)*TerminalRows.allowance v a.k f r₂ r₁)
    (e₁ : EulerReady B T a.b f r₁ r₂ u.T a.m c₁ s₁)
    (e₂ : EulerReady A U a.b f r₂ r₁ u.T a.m c₂ s₂)
    (h₁ : SyncReady B T a.b f r₁ r₂ c₁ s₁ C (fit₁).bounded)
    (h₂ : SyncReady A U a.b f r₂ r₁ c₂ s₂ C (fit₂).bounded) :
    (B.Joined a.b f r₂ r₁ → TerminalRows.Path T u.T f r₁ r₂ a.b a.m) ∧
    (A.Joined a.b f r₁ r₂ → TerminalRows.Path U u.T f r₂ r₁ a.b a.m) := by
  obtain ⟨⟨H₁,hx,hx'⟩,⟨H₂,hy,hy'⟩⟩ := MeanCov.geometry_pair x y a.k v d hv.hg.le hc hw
  constructor
  · refine scheduled u q a hv hg lim B T f r₁ r₂ c₁ (gain_sign hv ha₁) H₂ hy hy' rfl
      ?_ rfl rfl ?_ ht₂ he₂ e₁ h₁
    · change (Fintype.card (parts d w false) : ℝ) = _
      rw [part_count,Nat.cast_add,AngleTerminal.shared_card,Fintype.card_coe,active_card]
      rfl
    · unfold read₂
      exact energy₂ x y a.k v d hv a₂ U _ a.b
  · refine scheduled u q a hv hg lim A U f r₂ r₁ c₂ (gain_sign hv ha₂) H₁ hx hx' rfl
      ?_ rfl rfl ?_ ht₁ he₁ e₂ h₂
    · change (Fintype.card (parts d w true) : ℝ) = _
      rw [part_count,Nat.cast_add,AngleTerminal.shared_card,Fintype.card_coe,active_card]
      rfl
    · unfold read₁
      exact energy₁ x y a.k v d hv a₁ T _ a.b

end Six.MeanDegrade
