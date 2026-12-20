import Six.HotPair

/-! # The common price on the two physical tables -/

noncomputable section
namespace Six.TerminalRows

open Real Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i j : Row) (b : Heats)
    (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)

local notation "f" => common x y k v d
local notation "p₁" => assign (t := t) (x := x) (d := d) (w := width k v.g) (j := false) u hv hu hu'.le (priced T b i)
local notation "p₂" => assign (t := t) (x := y) (d := d) (w := width k v.g) (j := true) u hv hu hu'.le (priced U b j)
local notation "i₁" => FrameResidual.measure T U a₁ hv.hg p₁
local notation "i₂" => FrameResidual.measure U T a₂ hv.hg p₂
local notation "r₁" => firstRow x y k v d hv a₁ T i₁
local notation "r₂" => secondRow x y k v d hv a₂ U i₂

set_option maxHeartbeats 500000 in
theorem paired_records (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W) :
    ∃ (R : PilotCharge.Record x k (design d (width k v.g) false x v) T.s v r₁ r₂)
      (S : PilotCharge.Record y k (design d (width k v.g) true y v) U.s v r₂ r₁),
      R.W = t.W ∧ S.W = t.W := by
  have hx : v.g*v.r ≤ 3*v.g := by
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le
  have hw₁ := T.residual_bounds r₁ r₂ rfl hv.hg hδ hW hk
    (T.shared_bound U a₁ a₂ 3 ha₁ ha₂ hv.hg hx le_rfl hδ hsmall hpair)
  have hw₂ := U.residual_bounds r₂ r₁ rfl hv.hg hδ hW hk
    (U.shared_bound T a₂ a₁ 3 ha₂ ha₁ hv.hg hx le_rfl hδ hsmall hpair)
  exact ⟨record T r₁ r₂ rfl rfl rfl hw₁.1,record U r₂ r₁ rfl rfl rfl hw₂.1,rfl,rfl⟩

end Six.TerminalRows
