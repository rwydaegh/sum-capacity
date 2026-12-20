import Six.HotTable
import Six.TerminalPaths

/-!
# Both terminal budgets from the two measured pilot tables

The high reference heat is common. Each table fixes the terminal
divergence on its own. The residual bounds use both tables.
-/

noncomputable section
namespace Six.TerminalRows

open Real Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters

section One

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (b : Heats) (i : Row)

def priced : Row :=
  { i with TD := TD x d w j v b T, hTD := TD_nonneg x d w j v b T }

end One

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
theorem budgets (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W) :
    Budget v k b f r₁ r₂ u (observedLow x d (width k v.g) false v (b.D+4) 1) ∧
    Budget v k b f r₂ r₁ u (observedLow y d (width k v.g) true v (b.D+4) 1) := by
  have hx : v.g*v.r ≤ 3*v.g := by
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le
  have hw₁ := T.residual_bounds r₁ r₂ rfl hv.hg hδ hW hk
    (T.shared_bound U a₁ a₂ 3 ha₁ ha₂ hv.hg hx le_rfl hδ hsmall hpair)
  have hw₂ := U.residual_bounds r₂ r₁ rfl hv.hg hδ hW hk
    (U.shared_bound T a₂ a₁ 3 ha₂ ha₁ hv.hg hx le_rfl hδ hsmall hpair)
  have ht := add_pos_of_pos_of_nonneg t.θ_pos hu
  exact ⟨table_budget x d _ false v b T f u hv ht hu' rfl rfl hw₁.2 rfl
    ⟨record T r₁ r₂ rfl rfl rfl hw₁.1⟩,
    table_budget y d _ true v b U f u hv ht hu' rfl rfl hw₂.2 rfl
    ⟨record U r₂ r₁ rfl rfl rfl hw₂.1⟩⟩

end Six.TerminalRows
