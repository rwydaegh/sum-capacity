import Six.SyncJoinPair
import Six.HotAxes

/-! The two projections used in the hot cost are fixed continuous
linear maps on the full synchronized source. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real PilotCharge HotAxes SyncJoin
open scoped Classical

variable {n : ℕ} (x : Word n) (d : Design x)
    (A : Finset (Fin d.dimK ⊕ Fin d.dimV)) (hA : ∀ i, Sum.inr i ∉ A)

local notation "l" => Fintype.card A
local notation "m" => Fintype.card (highSet x d A)
local notation "F" => pilotSplit x d A hA

def splitLinear : Space d.dimK →L[ℝ] Space m × Space l :=
  LinearMap.toContinuousLinearMap
    { toFun := F
      map_add' := pilot_add x d A hA
      map_smul' := by intro c z; rfl }

def separate : Space (d.dimK+d.dimV) →L[ℝ] (Space m × Space l) × Space d.dimV :=
  let u := (unstack d.dimK d.dimV).toContinuousLinearMap
  (((splitLinear x d A hA).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)).comp u

def lowMap : Space (d.dimK+d.dimV) →L[ℝ] Space l :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (separate x d A hA))

def sideMap : Space (d.dimK+d.dimV) →L[ℝ] Space (m+d.dimV) :=
  let g := separate x d A hA
  let first := (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp g)
  let second := (ContinuousLinearMap.snd ℝ _ _).comp g
  (unstack m d.dimV).symm.toContinuousLinearMap.comp (first.prod second)

theorem low_apply (p : Space d.dimK) (s : Space d.dimV) :
    lowMap x d A hA (stack p s) = (F p).2 := by
  change ((F) ((unstack d.dimK d.dimV ((unstack d.dimK d.dimV).symm (p,s))).1)).2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem side_apply (p : Space d.dimK) (s : Space d.dimV) :
    sideMap x d A hA (stack p s) = stack (F p).1 s := by
  let z := unstack d.dimK d.dimV ((unstack d.dimK d.dimV).symm (p,s))
  change stack ((F) z.1).1 z.2 = _
  unfold z
  rw [ContinuousLinearEquiv.apply_symm_apply]

end Six.MeanDegrade
