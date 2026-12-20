import Six.HighSyncReady
import Six.HighUniform
import Six.MeanDegradeScheduledPair

/-! # The two signed receivers use the same pilot tables

The output errors can be fixed before the two rows are populated.
The entropy comparisons then use the corresponding observations.
-/

noncomputable section
namespace Six.TerminalRows

open Real Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters Filter SyncJoin MeanDegrade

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
    (A : T.PilotDraw) (B : U.PilotDraw)

local notation "w" => width a.k v.g
local notation "f" => common x y a.k v d
local notation "s₁" => clocks u d w false x hv lim
local notation "s₂" => clocks u d w true y hv lim
local notation "fit₁" => clocks_fit u d w false x hv lim a.width
local notation "fit₂" => clocks_fit u d w true y hv lim a.width
local notation "L₁" => read₁ x y a.k v d hv a₁ T U a.b u.T u.hT.le (pilot_lt a)
local notation "L₂" => read₂ x y a.k v d hv a₂ T U a.b u.T u.hT.le (pilot_lt a)
local notation "c₁" => (a₁/√v.g)
local notation "c₂" => (a₂/√v.g)

include hc hw ha₁ ha₂ in
set_option maxHeartbeats 1300000 in
theorem measured_entropy
    (hl : u.Long) (hN : q.N ≤ u.M) (cap : Setup.Caps C.base Setup.fixedBand)
    (ho : ∃ e₁ e₂ : ℝ, ∀ i j : Row,
      (L₁ i).err = e₁ → (L₂ j).err = e₂ →
      FrameResidual.Output a.k v f (L₁ i) (L₂ j) ∧ FrameResidual.Output a.k v f (L₂ j) (L₁ i))
    (he : ∀ i j : Row, (L₁ i).T = A.cost a.b → (L₂ j).T = B.cost a.b →
      (L₁ i).EL = v.g*(1+v.p)*TerminalRows.allowance v a.k f (L₁ i) (L₂ j) →
      (L₂ j).EL = v.g*(1+v.p)*TerminalRows.allowance v a.k f (L₂ j) (L₁ i) →
      EulerReady B T a.b f (L₁ i) (L₂ j) u.T a.m c₁ s₁ ∧
      EulerReady A U a.b f (L₂ j) (L₁ i) u.T a.m c₂ s₂) :
    Entropy x y a.k v d hv a₁ a₂ T U a.b u.T u.hT.le (pilot_lt a) A B a.m := by
  obtain ⟨e₁,e₂,hout⟩ := ho
  refine ⟨e₁,e₂,?_⟩
  intro i j ht₁ ht₂ hi hj hb₁ hb₂
  obtain ⟨ho₁,ho₂⟩ := hout i j hi hj
  obtain ⟨he₁,he₂⟩ := he i j ht₁ ht₂ hb₁ hb₂
  have hr₁ := sync_ready u q a hv lim B T f (L₁ i) (L₂ j) c₁ hl hN cap (fit₁).bounded
  have hr₂ := sync_ready u q a hv lim A U f (L₂ j) (L₁ i) c₂ hl hN cap (fit₂).bounded
  exact ⟨ho₁,ho₂,scheduled_pair u q a hv hg lim x y d hc hw a₁ a₂ ha₁ ha₂ T U A B i j
    ht₁ ht₂ hb₁ hb₂ he₁ he₂ hr₁ hr₂⟩

end Six.TerminalRows
