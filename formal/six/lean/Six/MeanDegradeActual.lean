import Six.MeanDegradeReal

/-! The displacement plan with the two pilot noise decompositions. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks SyncJoin
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))
    {i z : Row} {f : Frame}

local notation "e" => T.disclosure.experiment
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "m" => highSize d w (!j)
local notation "p" => pilotSize d w (!j)
local notation "l" => Fintype.card (lowSet x d w j v)
local notation "h" => Fintype.card (DirectSim.weak d w j)
local notation "X" => T.originalX D.ξ a c
local notation "U" => T.originalU D.ξ
local notation "A" => weakMap d w j
local notation "L" => lowArrange d w j x v
local notation "μ" => T.originalBase b
local notation "S" => slots d w (!j)
local notation "Ξ₀" => CostLow.Sample T.OriginalPoint l h
local notation "g" => noises d w (!j) k v b

local notation "Z" => physical D b s
local notation "N₀" => partner (Ω := T.OriginalPoint) S A L v.g
local notation "B₀" => basePilot D
local notation "W" => baseHigh D b
local notation "R" => baseNoise T

set_option maxHeartbeats 550000 in
theorem fresh_physical (J : CostLow.Joined μ X U (v.t + WeakNoise.variance k v b) (1+v.p)
      (TerminalRows.allowance v k f z i)) {δ : ℝ} (hv : Valid v δ) :
    MeasurePreserving (fun z => ((B₀ z,W z),R z)) J.law
      ((J.law.map (fun z => (B₀ z,W z))).prod (pilotNoise d w (!j) k v b)) := by
  let C := fun z : T.OriginalPoint => (bare D z.1,(X z).2)
  have hh := independent_lift (B := C) (N := additions T) J.original (bare_law D b hv)
  exact hh

set_option maxHeartbeats 550000 in
def drawn {δ : ℝ} (hv : Valid v δ) (hq : s.q = b.q)
    (J : CostLow.Joined μ X U (v.t + WeakNoise.variance k v b) (1+v.p)
      (TerminalRows.allowance v k f z i))
    (ht : z.T = D.cost b) (he : z.EL = v.g*(1+v.p)*TerminalRows.allowance v k f z i) :
    Drawn d w (!j) k v b z (original e k v (highAxis d w j)) J.law s Z := by
  have hx := T.originalX_meas D.ξ a c D.measurable
  have hu := T.originalU_meas D.ξ D.measurable
  have hi := T.originalX_lp D.ξ a c b D.joint
  have hj := T.originalU_lp D.ξ b D.joint
  have hM := second_moments S A L v.g J s hx hu hv.hg.le hi hj
    (T.originalX_center D.ξ a c b D.joint) (T.originalU_center D.ξ b D.joint)
  have hc : z.T = WeakNoise.minimum ((μ).map X) (v.t + WeakNoise.variance k v b) := by
    rw [T.originalX_law D.ξ b D.measurable]
    exact ht
  have hv₀ := (bare_lp D b hv hi hj).comp_measurePreserving J.original
  refine ⟨N₀,B₀,W,R,highArrange d w j,second_meas S A L v.g s hx hu,
    partner_meas S A L v.g,(bare_meas D).comp measurable_fst.fst.fst,
    hx.snd.comp measurable_fst.fst,hM.1,hv₀,hM.2,?_,physical_low D b s,?_,
    physical_product D b s hv J,?_,?_⟩
  · intro ω
    rw [physical_high,smul_inv_smul₀ (sqrt_pos.mpr (s.hd.trans_le s.hdq)).ne']
  · exact fresh_physical D b J hv
  · have hs : sndMap p m ∘ Z = fun ω => (√b.q)⁻¹ • W ω := by
      funext ω
      rw [Function.comp_apply,physical_high,hq]
    rw [hs]
    exact (warm_original T D.ξ b D.measurable D.coords).comp J.original
  · exact (encode_power s J.law (diff S A L v.g X U) W).trans_le
      (diff_cost S A L J hx hv.hg.le hc he)

end Six.MeanDegrade
