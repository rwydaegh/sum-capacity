import Six.TerminalLow

/-!
# Heating the low observation while keeping its side observation fixed

The pilot comparison controls the score when all noises have unit
variance. Any side observation obtained by adding independent Gaussian
noise can only decrease this score.
-/

noncomputable section
namespace Six.TerminalSegment

open MeasureTheory Letters Letters.Entropy Finset Real FineDiagonal HeatBlocks

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (V : ι → E)
    (Q S : κ → ℝ) [DecidableEq κ] (A : Finset κ)

def raise (h : ℝ) (i : κ) := if i ∈ A then S i + h else S i

theorem upper (hQ : ∀ i, 0 ≤ Q i) (hS : ∀ i, 1 ≤ S i) {h : ℝ} (hh : 0 ≤ h) :
    D e p V Q S - D e p V Q (raise S A h) ≤
      h * ∑ i ∈ A, J e p V Q (fun _ => 1) i := by
  let d (i : κ) := if i ∈ A then h else 0
  have hd (i : κ) : 0 ≤ d i := ite_nonneg hh le_rfl
  have hs (i : κ) : 0 < S i := one_pos.trans_le (hS i)
  obtain ⟨t, ht, he⟩ := segment_drop e p V Q S d hd hs
    (fun i => add_pos_of_nonneg_of_pos (hQ i) (hs i))
  have ha : raise S A h = fun i => S i + d i := by
    funext i
    by_cases hi : i ∈ A <;> simp [raise,d,hi]
  rw [ha, ← he]
  have hl (i : κ) : 1 ≤ S i + t*d i :=
    (hS i).trans (le_add_of_nonneg_right (mul_nonneg ht.1.le (hd i)))
  have hb (i : κ) := score_mono e p V Q (fun _ => 1) _ hQ (fun _ => one_pos) hl i
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hd i)).trans_eq ?_
  simp only [d,ite_mul,zero_mul,← sum_filter,Finset.filter_mem_eq_inter,univ_inter,mul_sum]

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

/-- This difference is also the drop of the conditional divergence.
The divergence of the side observation cancels. -/
theorem heat_low (k : Constants) (u : ℝ) (hv : Valid v δ)
    (hτ : 0 < k.θ + u) (hτ' : k.θ + u < 1)
    (S : Fin (F).dimK ⊕ Fin (F).dimV → ℝ) (hS : ∀ i, 1 ≤ S i)
    {D : ℝ} (hD : 1 ≤ D) :
    HeatBlocks.D axes x.p x.X refQ S -
        HeatBlocks.D axes x.p x.X refQ (raise S A (D-1)) ≤
      (D-1)/(1-(k.θ+u)) * charge (x := x) (d := a) (w := w) (j := j) (v := v) (k := k) u := by
  have hq : ∀ i, 0 ≤ (ref) i := fun _ => power_nonneg a w j v hv _
  have hs := (physical x a w j v k u hv hτ hτ').1
  have hl := upper axes x.p x.X refQ S A (ref_nonneg x F ref hq) hS (sub_nonneg.mpr hD)
  have he := (sum_le_sum_of_subset_of_nonneg
    (show (A) ⊆ pilots x F from filter_subset _ _)
    (fun i _ _ => HeatBlocks.J_nonneg axes x.p x.X refQ (fun _ => 1) i)).trans hs
  exact (hl.trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hD))).trans_eq
    (by rw [div_mul_eq_mul_div, mul_div_assoc])

end Six.TerminalRows
