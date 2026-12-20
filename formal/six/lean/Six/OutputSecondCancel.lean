import Six.OutputSecondLow
import Six.LowActual

/-! Cancel the clean shared and private residual observations after
revealing both labels. The cost of the missing low observation is
exactly its conditional divergence at unit heat. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset
  Frames FrameCov FrameClean TerminalRows PhasePrice MeasureTheory
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "F" => design d w j x v
local notation "axes" => terminalAxes x F
local notation "ref" => terminalQ x F (powerAt x d w j v (FramePilotRef.power d w j v))
local notation "L" => lowSet x d w j v

def cleanHigh := Heat.H x.p (fun i => FrameLabel.project axes (L)ᶜ (x.X i)) 1

def cleanLowRef := (k₀ d w : ℝ) * log (CL v.p) +
  (measuredPower x d w j false false - k₀ d w * v.p)/CL v.p

def cleanActiveRef := (Frames.count d w (!j) j : ℝ) * log (C v.g v.s) +
  (measuredPower x d w j (!j) j - Frames.count d w (!j) j * P0 v.g v.s)/C v.g v.s

theorem sum_low (f : Space n → ℝ) :
    (∑ i ∈ L, f ((axes) i)) =
      ∑ i, if tag d w i = (false,false) then f (FrameLabel.direct d w j i) else 0 := by
  let S := (parts d w j)ᶜ
  let a (i : Fin (Fintype.card S)) := ((Fintype.equivFin S).symm i).val
  have he (i : Fin (F).dimK) : (axes) (.inl i) = FrameLabel.direct d w j (a i) := by
    apply ext_inner_right ℝ
    intro z
    rw [terminalAxes_inl]
    rfl
  let g (i : d.Index) := if tag d w i = (false,false)
    then f (FrameLabel.direct d w j i) else 0
  have hs : (∑ i ∈ S, g i) = ∑ i, g i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hh : tag d w i ≠ (false,false) := by
      intro h
      exact hi (by cases j <;> simp [S,parts,h])
    exact ite_eq_right hh
  refine Eq.trans ?_ hs
  simp only [lowSet, pilots, sum_filter, Fintype.sum_sum_type, Sum.isLeft_inl,
    Sum.isLeft_inr, Sum.elim_inl, he, ↓reduceIte, Bool.false_eq_true,
    sum_const_zero, add_zero]
  change (∑ i, g (a i)) = _
  rw [← Equiv.sum_comp (Fintype.equivFin S) (fun i => g (a i))]
  simp only [a, Equiv.symm_apply_apply]
  exact S.sum_attach g

theorem low_cross :
    (∑ i ∈ L, cost v.p (HeatBlocks.energy axes x.p x.X i)) = cleanLowRef x d w j v := by
  simp_rw [show ∀ i, HeatBlocks.energy axes x.p x.X i = axisPower x ((axes) i)
    from fun i => (axisPower_sum x ((axes) i)).symm]
  refine (sum_low x d w j v (fun z => cost v.p (axisPower x z))).trans ?_
  exact cost_sum d w (fun i => axisPower x (FrameLabel.direct d w j i)) false false v.p

theorem clean_low (hp : 0 ≤ v.p) :
    lowCost x d w j v = cleanLowRef x d w j v + cleanHigh x d w j v - x.H 1 := by
  rw [lowCost, conditional_low x axes L ref v.p hp (on_low x d w j v),low_cross]
  rfl

variable {k : Constants} {t : Scales k v}
    (T : Table t x d w j) {δ : ℝ}

def givenLabel := ∫ z, postH x k F T.s z ∂law x k F

/-- After subtracting the clean entropy given the label, the two
low-coordinate costs are a single conditional divergence. -/
theorem cancel (hv : Valid v δ) :
    cleanHigh x d w j v - givenLabel x d w j v T =
      cleanActiveRef x d w j v - FramePilotRef.loss x d w j v 1 +
        T.cleanInfo 1 + lowCost x d w j v := by
  have hl : FramePilotRef.loss x d w j v 1 + pilotH x F =
      cleanActiveRef x d w j v + cleanLowRef x d w j v := loss_unit x d w j v hv
  have hc : x.H 1 = pilotH x F + givenLabel x d w j v T + T.cleanInfo 1 :=
    clean_chain x k F T.s T.hw T.hp
  rw [clean_low x d w j v hv.hp.le]
  linarith only [hl,hc]

end Six.OutputSecond
