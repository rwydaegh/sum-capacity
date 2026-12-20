import Six.TerminalHot

/-!
# Heating a subset of a word

The reference on the heated coordinates is pure noise after masking.
Its contribution to the divergence vanishes for every noise level.
-/

noncomputable section
namespace Six.TerminalSegment

open MeasureTheory Letters Letters.Entropy Finset Real FineDiagonal HeatBlocks FineRotation

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (V : ι → E)
    (Q S : κ → ℝ) [DecidableEq κ] (A : Finset κ)

def mask (i : ι) := diag e (fun l => if l ∈ A then 0 else 1) (V i)
def rest (l : κ) := if l ∈ A then 0 else Q l

def conditional := D e p V Q S - D e p (mask e V A) (rest Q A) S

private def cost (q s a : ℝ) := log (q+s) + (a+s)/(q+s) - 1 - log s

omit [DecidableEq κ] in
private theorem display :
    D e p V Q S = (∑ l, cost (Q l) (S l) (energy e p V l)) -
      2 * entropy p (centers e V S) + (Module.finrank ℝ E : ℝ) * (1 + log (2 * π)) := by
  unfold D HeatBlocks.H cost
  rw [sum_sub_distrib (f := fun l => log (Q l + S l) +
    (energy e p V l + S l)/(Q l + S l) - 1) (g := fun l => log (S l))]
  ring

theorem unchanged {h : ℝ} (hh : 0 ≤ h) (hs : ∀ i, 0 < S i) :
    D e p (mask e V A) (rest Q A) (raise S A h) =
      D e p (mask e V A) (rest Q A) S := by
  have hc : centers e (mask e V A) (raise S A h) = centers e (mask e V A) S := by
    funext i
    apply e.repr.injective
    ext k
    by_cases hk : k ∈ A <;>
      simp [centers,mask,diag_inner,raise,hk,OrthonormalBasis.repr_apply_apply]
  rw [display,display e p _ _ S,hc]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A
  · have he : energy e p (mask e V A) k = 0 := by
      simp [energy,mask,diag_inner,hk]
    have hu := add_pos_of_pos_of_nonneg (hs k) hh
    simp only [cost,rest,raise,ite_eq_left hk,he,zero_add,div_self (hs k).ne',div_self hu.ne']
    ring
  · simp only [raise,ite_eq_right hk]

theorem change_heat {h : ℝ} (hh : 0 ≤ h) (hs : ∀ i, 0 < S i) :
    conditional e p V Q S A - conditional e p V Q (raise S A h) A =
      D e p V Q S - D e p V Q (raise S A h) := by
  unfold conditional
  rw [unchanged e p V Q S A hh hs,sub_sub_sub_cancel_right]

end Six.TerminalSegment

namespace Six.TerminalRows

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset Frames
  TerminalSegment
open scoped Classical

variable {n : ℕ} (x : Word n) {P R : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference) {δ : ℝ}

local notation "F" => design a w j x v
local notation "ref" => powerAt x a w j v (FramePilotRef.power a w j v)
local notation "axes" => terminalAxes x F
local notation "refQ" => terminalQ x F ref
local notation "A" => lowSet x a w j v

def reading (B h : ℝ) (i : Fin (F).dimK ⊕ Fin (F).dimV) :=
  if i ∈ A then h else B

def lossGiven (B h : ℝ) :=
  TerminalSegment.conditional axes x.p x.X refQ (reading x a w j v B h) A

/-- Fixed outside noise B. The low coordinates are heated from 1 to D. -/
theorem conditional_drop (k : Constants) (u : ℝ) (hv : Valid v δ)
    (hτ : 0 < k.θ + u) (hτ' : k.θ + u < 1)
    {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D) :
    lossGiven x a w j v B 1 ≤ lossGiven x a w j v B D +
      (D-1)/(1-(k.θ+u)) * charge (x := x) (d := a) (w := w) (j := j) (v := v) (k := k) u := by
  let S := reading x a w j v B 1
  have hs : ∀ i, 1 ≤ S i := by
    intro i
    unfold S reading
    split <;> first | exact hB | exact le_rfl
  have he : reading x a w j v B D = raise S A (D-1) := by
    funext i
    by_cases hi : i ∈ A <;> simp [raise,S,reading,hi]
  unfold lossGiven
  rw [he,add_comm,← sub_le_iff_le_add,change_heat _ _ _ _ S _ (sub_nonneg.mpr hD)
    (fun i => one_pos.trans_le (hs i))]
  exact heat_low x a w j v k u hv hτ hτ' S hs hD

end Six.TerminalRows
