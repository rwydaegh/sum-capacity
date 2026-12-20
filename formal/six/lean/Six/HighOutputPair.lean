import Six.HighOutputFacts
import Six.HighOutputs

/-! # Both sets of output data come from one pair of pilot tables -/

noncomputable section
namespace Six.TerminalRows

open Real Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters SyncJoin OutputSecond

variable {B R : ℝ} {C : Setup.Calibration B R} (z : Setup.Schedule C) (q : z.Price)
  (a : Choice (z.data q))

def ReceiverTest : Prop :=
  ∀ {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d (width k v.g) (!j)) (U : Table t y d (width k v.g) j)
    (b : ℝ) (f : Frame) (i l : Row) (u : ℝ), Valid v (1/100) →
      Facts (j := j) T U b f i l u → OutputSecond.estimates (j := j) T U b f i l u

set_option maxHeartbeats 1300000 in
theorem outputs_of_test (h : ReceiverTest) : Outputs z q a := by
  intro v hv hβα hα ready hg hsmall a₁ a₂ ha₁ ha₂ n hn x y hc d w hw hx hy hxy T U A D hA hD f i l
  let i₀ := initialRow 0 0 0
  have hδ : (a.scales hv hg).δ ≤ 1 := a.hδ'.le.trans (by norm_num)
  have he : v.g*v.r ≤ 3*v.g := by
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le
  obtain ⟨L,R,_,_⟩ := paired_records x y a.k v d hv a₁ a₂ T U i₀ i₀ a.b z.T z.hT.le
    (pilot_lt a) ha₁ ha₂ hδ a.unit a.decay hsmall a.shared
  have h₁ := (T.residual_bounds i l rfl hv.hg hδ a.unit a.decay
    (T.shared_bound U a₁ a₂ 3 ha₁ ha₂ hv.hg he le_rfl hδ hsmall a.shared)).2
  have h₂ := (U.residual_bounds l i rfl hv.hg hδ a.unit a.decay
    (U.shared_bound T a₂ a₁ 3 ha₂ ha₁ hv.hg he le_rfl hδ hsmall a.shared)).2
  exact ⟨h (j := true) T U a₁ f i l z.T hv
      ⟨L,R,rfl,rfl,rfl,h₂,rfl,rfl,rfl,ha₁,ready.narrow,hw,z.hT.le,z.hT,pilot_lt a,
        ready.small,ready.pilot,hβα,hα,ready.output⟩,
    h (j := false) U T a₂ f l i z.T hv
      ⟨R,L,rfl,rfl,rfl,h₁,rfl,rfl,rfl,ha₂,ready.narrow,hw,z.hT.le,z.hT,pilot_lt a,
        ready.small,ready.pilot,hβα,hα,ready.output⟩⟩

theorem master_of_test (h : ReceiverTest) : Joins.Master := by
  apply master_of_measurements
  intro B R C u q cap hl hN a
  exact measurements_of_outputs u q a cap hl hN (outputs_of_test u q a h)

end Six.TerminalRows
