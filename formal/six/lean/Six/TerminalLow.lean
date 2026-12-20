import Six.TerminalSegment
import Six.TerminalDrop
import Six.TerminalScore
import Six.TerminalRows

/-!
# The cost of the low coordinates at unit heat

The loss of the pilot between the two heats is a difference of joint
divergences. The part observed at the receiver stays at unit heat.
Only the pilot coordinates contribute to the derivative.
-/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset
open scoped Classical

variable {n : ℕ} (x : Word n) (d : Design x) (q : Fin d.dimK → ℝ)

local notation "I" => Fin d.dimK ⊕ Fin d.dimV
local notation "e" => terminalAxes x d
local notation "Q" => terminalQ x d q

def pilots : Finset I := univ.filter (fun i => i.isLeft = true)

theorem ref_nonneg (hq : ∀ i, 0 ≤ q i) : ∀ l, 0 ≤ (Q) l := by
  rintro (i|i)
  · exact hq i
  · exact le_rfl

theorem score {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1) (hq : ∀ i, 0 ≤ q i) :
    ∑ i ∈ pilots x d, FineDiagonal.J e x.p x.X Q (fun _ => 1) i ≤
      (atHeat x d q τ - atHeat x d q 1 + 2 * lateBonus x d τ 1) / (1-τ) := by
  rw [← terminal_drop, terminalHeat_one]
  refine TerminalSegment.subset e x.p x.X Q (terminalHeat x d τ)
    (pilots x d) ht' (ref_nonneg x d q hq) ?_ ?_ ?_
  · rintro (i|i)
    · exact ht
    · exact one_pos
  · rintro (i|i)
    · exact ht'.le
    · exact le_rfl
  · rintro (i|i) hi
    · exact le_rfl
    · simp [pilots] at hi

theorem conditional {τ p : ℝ} (A : Finset I)
    (ht : 0 < τ) (ht' : τ < 1) (hq : ∀ i, 0 ≤ q i)
    (hp : 0 ≤ p) (hA : A ⊆ pilots x d) (hl : ∀ i ∈ A, (Q) i ≤ p) :
    0 ≤ TerminalScore.T1 e x.p x.X Q A ∧ TerminalScore.T1 e x.p x.X Q A ≤
      (1+p) * ((atHeat x d q τ - atHeat x d q 1 + 2 * lateBonus x d τ 1) / (1-τ)) := by
  obtain ⟨hl₀, hb⟩ := TerminalScore.unit e x.p x.X Q A (ref_nonneg x d q hq) hl
  have he := score x d q ht ht' hq
  exact ⟨hl₀, hb.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hA (fun i _ _ => HeatBlocks.J_nonneg e x.p x.X Q _ i)).trans he)
    (by positivity))⟩

section Measured

open Frames

variable {P R : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference) {δ : ℝ}

local notation "F" => design a w j x v
local notation "ref" => powerAt x a w j v (FramePilotRef.power a w j v)
local notation "axes" => terminalAxes x F
local notation "refQ" => terminalQ x F ref

/-- Only the common low axes of the two words. -/
def lowSet : Finset (Fin (F).dimK ⊕ Fin (F).dimV) :=
  (pilots x F).filter (Sum.elim (fun i =>
    tag a w ((Fintype.equivFin ↥((parts a w j)ᶜ : Finset a.Index)).symm i).val =
      (false,false)) (fun _ => False))

def lowCost := TerminalScore.T1 axes x.p x.X refQ (lowSet x a w j v)

theorem low_power : ∀ i ∈ lowSet x a w j v, (refQ) i ≤ v.p := by
  rintro (i|i) hi
  · have hh : tag a w ((Fintype.equivFin ↥((parts a w j)ᶜ : Finset a.Index)).symm i).val =
        (false,false) := (mem_filter.mp hi).2
    change FramePilotRef.power a w j v _ ≤ v.p
    unfold FramePilotRef.power
    rw [hh, ite_eq_right]
    cases j <;> decide
  · exact False.elim (mem_filter.mp hi).2

theorem physical (k : Constants) (u : ℝ) (hv : Valid v δ)
    (hτ : 0 < k.θ + u) (hτ' : k.θ + u < 1) :
    let B := charge (x := x) (d := a) (w := w) (j := j) (v := v) (k := k) u
    (∑ i ∈ pilots x F, FineDiagonal.J axes x.p x.X refQ (fun _ => 1) i ≤ B / (1-(k.θ+u))) ∧
    0 ≤ lowCost x a w j v ∧
      lowCost x a w j v ≤ (1+v.p) * (B / (1-(k.θ+u))) := by
  have hq : ∀ i, 0 ≤ (ref) i := fun _ => power_nonneg a w j v hv _
  exact ⟨score x F ref hτ hτ' hq,conditional x F ref (lowSet x a w j v)
    hτ hτ' hq hv.hp.le (filter_subset _ _) (low_power x a w j v)⟩

end Measured

end Six.TerminalRows
