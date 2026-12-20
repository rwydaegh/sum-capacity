import Six.LowConditional
import Six.TerminalLow
import Letters.SideEntropy

/-! The difference between the clean entropy and its non-low marginal
recovers the exact conditional low divergence. This charges the low
disclosure and the marginal low divergence together. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
open Finset MeasureTheory Real FineRotation
open scoped RealInnerProductSpace

section Mask

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (x : Word n) (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    (Q : κ → ℝ)

local notation "m" => Fintype.card A
local notation "l" => Fintype.card (Aᶜ : Finset κ)
local notation "U" => LowAxes.coordinates e A
local notation "X" => (fun i => diag e (fun j => ite (j ∈ A) 0 1) (x.X i))
local notation "Y" => (fun i => FrameLabel.project e Aᶜ (x.X i))

/-- The selected coordinates contain no signal in the masked word.
Only the entropy of their pure noise remains. -/
theorem mask_entropy {t : ℝ} (ht : 0 < t) :
    Heat.H x.p X t = Heat.H x.p Y t + m * log t := by
  have ha : active U ∘ X = (0 : x.I → Space m) := by
    funext i
    exact congrArg Prod.snd (LowAxes.split_mask e A (x.X i))
  have hi : inactive U ∘ X = Y := by
    funext i
    exact congrArg Prod.fst (LowAxes.split_mask e A (x.X i))
  have hz (q : Law x.I) : scaledEntropy (√t) q (0 : x.I → Space m) =
      (m : ℝ) * (1 + log (2 * π) + log t)/2 := by
    have hu : units (√t) (0 : x.I → Space m) = 0 := by ext; simp [units]
    rw [scaledEntropy_eq (sqrt_pos.mpr ht), hu, log_sqrt ht.le, eq_div_iff (by norm_num),
      mul_comm, mul_add, doubled_entropy_zero, log_mul (by positivity) (exp_pos _).ne', log_exp]
    simp only [Space, finrank_euclideanSpace_fin]
    ring
  have hs := scaledEntropy_split U (sqrt_pos.mpr ht) x.p X
  let := sideLaw_probability (sqrt_pos.mpr ht) x.p Y
  simp only [hi,ha,hz,integral_const,probReal_univ,one_smul] at hs
  have hn : (n : ℝ) = (l : ℝ) + m := by exact_mod_cast (FrameLabel.dimensions e A).symm
  simp only [Heat.H, hs, Space, finrank_euclideanSpace_fin]
  rw [hn]
  ring

def cross (g B : ℝ) :=
  ∑ i ∈ A, (log B + (HeatBlocks.energy e x.p x.X i + g)/B - 1)

private theorem masked_cross {g B : ℝ} (hg : 0 < g) (hQ : ∀ i ∈ A, Q i + g = B) :
    let V := fun i => if i ∈ A then 0 else Q i
    (∑ i, (log (Q i + g) + (HeatBlocks.energy e x.p x.X i + g)/(Q i + g) - 1)) -
    (∑ i, (log (V i + g) + (HeatBlocks.energy e x.p X i + g)/(V i + g) - 1)) =
      cross x e A g B - m * log g := by
  dsimp only
  rw [← sum_sub_distrib, ← sum_add_sum_compl A]
  have h (i : κ) : HeatBlocks.energy e x.p X i =
      if i ∈ A then 0 else HeatBlocks.energy e x.p x.X i := by
    by_cases hi : i ∈ A <;> simp [HeatBlocks.energy, diag_inner, hi]
  have hz (i : κ) (hi : i ∈ Aᶜ) : (log (Q i + g) +
      (HeatBlocks.energy e x.p x.X i + g)/(Q i + g) - 1) -
      (log ((if i ∈ A then 0 else Q i) + g) +
      (HeatBlocks.energy e x.p X i + g)/((if i ∈ A then 0 else Q i) + g) - 1) = 0 := by
    rw [h, ite_eq_right (mem_compl.mp hi), ite_eq_right (mem_compl.mp hi), sub_self]
  rw [sum_eq_zero hz,add_zero,cross,Fintype.card_coe,← nsmul_eq_mul,← sum_const,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by
    rw [h,ite_eq_left hi,ite_eq_left hi,hQ i hi,zero_add,div_self hg.ne',
      add_sub_cancel_right]

theorem conditional_heat {g B : ℝ} (hg : 0 < g) (hQ : ∀ i ∈ A, Q i + g = B) :
    TerminalSegment.conditional e x.p x.X Q (fun _ => g) A =
      cross x e A g B + Heat.H x.p Y g - x.H g := by
  have hx : Heat.H x.p x.X g = x.H g := by
    simp only [Heat.H, Word.H, Space, finrank_euclideanSpace_fin]
  rw [TerminalSegment.conditional, HeatBlocks.D, HeatBlocks.D,
    HeatBlocks.H_isotropic _ _ _ hg, HeatBlocks.H_isotropic _ _ _ hg,
    hx]
  unfold TerminalSegment.mask TerminalSegment.rest
  rw [mask_entropy _ _ _ hg]
  have hc := masked_cross x e A Q hg hQ
  dsimp only at hc
  linear_combination hc

theorem conditional_low (p : ℝ) (hp : 0 ≤ p) (hQ : ∀ i ∈ A, Q i = p) :
    TerminalScore.T1 e x.p x.X Q A =
      (∑ i ∈ A, FramePilotRef.cost p (HeatBlocks.energy e x.p x.X i)) +
        Heat.H x.p Y 1 - x.H 1 := by
  refine (conditional_heat x e A Q (B := 1+p) one_pos
    (fun i hi => by rw [hQ i hi,add_comm])).trans ?_
  refine congrArg (fun r => r + Heat.H x.p Y 1 - x.H 1) ?_
  refine sum_congr rfl fun i _ => ?_
  unfold FramePilotRef.cost
  field_simp
  ring

end Mask
end Six.OutputSecond
