import Six.MeanDegradeInput
import Six.MeanDegradePacking

/-! The synchronized input for the selected table, with explicit
projections for the hot cost. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel GaussianInputs
  Real Comparison SyncJoin HotAxes FrameClean FrameLabel TerminalRows PilotCharge
open scoped ENNReal Classical

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    (a : Fin d.dimV → ℝ)

local notation "μ" => source x k d s h
local notation "P" => SyncJoin.pilot x k d
local notation "V" => SyncJoin.signal x k d s a

variable (A : Finset (Fin d.dimK ⊕ Fin d.dimV)) (hA : ∀ i, Sum.inr i ∉ A)
local notation "F" => pilotSplit x d A hA

theorem hot_eq (p H : ℝ) :
    2 * (CostLow.divergence (HotAugment.add
      ((HotDraw.means x k d s h F).map (scaled d.basis a)) H H H) (p+H)).toReal =
    SyncJoin.hot μ (lowMap x d A hA ∘ input x k d s a)
      (sideMap x d A hA ∘ input x k d s a) p H := by
  let X := scaled d.basis a ∘ HotDraw.base x k d s F ∘ tag x d
  have hx : Measurable X := (scaled_meas _ _).comp
    ((HotDraw.base_meas x k d s h F).comp (tag_meas x d))
  have he : (HotDraw.means x k d s h F).map (scaled d.basis a) = (μ).map X := by
    rw [HotDraw.means, ← (tags x k d s h).map_eq,
      Measure.map_map (HotDraw.base_meas x k d s h F) (tag_meas x d),
      Measure.map_map (scaled_meas _ _) ((HotDraw.base_meas x k d s h F).comp (tag_meas x d))]
  have hl : lowMap x d A hA ∘ input x k d s a = fun z => (X z).2 :=
    funext fun z => low_apply x d A hA (P z) (V z)
  have hr : sideMap x d A hA ∘ input x k d s a = fun z => pack _ _ (X z).1 :=
    funext fun z => side_apply x d A hA (P z) (V z)
  rw [he,hl,hr,cost_eq μ hx]

section Frame
variable {R S : Space n →ₗ[ℝ] Space n} (g : Planes.Decomposition R S)
    (w : ℝ) (q : Bool) (v : Reference) (b : Heats)
    {t : Scales k v} (T : Table t x g w q)
    (r : PilotCharge.Record x k (design g w q x v) T.s v i j)

local notation "D" => design g w q x v
local notation "B" => lowSet x g w q v
local notation "M" => selected x g w q v
local notation "σ" => frameScale x g w q v k b
local notation "Y" => input x k D T.s σ

theorem measured_hot :
    hotLoss x g w q v k b T r =
      SyncJoin.hot (source x k D T.s r) (lowMap x D B M ∘ Y)
        (sideMap x D B M ∘ Y) (v.p+k.θ) b.H :=
  hot_eq x k D T.s r σ B M (v.p+k.θ) b.H

end Frame
end Six.MeanDegrade
