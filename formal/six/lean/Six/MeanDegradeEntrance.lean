import Six.HighTilt
import Six.WeakBudget

/-! The additional pilot noise in the paired planes. The variance in
every active direction is nonnegative, including on unpaired lines. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison PhasePrice WeakNoise
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats) {δ : ℝ}

abbrev count := Fintype.card (active d w j)

def sine (i : Fin (count d w j)) :=
  s ((Fintype.equivFin (active d w j)).symm i).val.val ^ 2

theorem sine_bounds (i : Fin (count d w j)) :
    0 ≤ sine d w j i ∧ sine d w j i ≤ 1 := by
  let a := ((Fintype.equivFin (active d w j)).symm i).val.val
  change 0 ≤ s a ^ 2 ∧ s a ^ 2 ≤ 1
  exact ⟨sq_nonneg _, (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (s_c a).2.2⟩

theorem sine_sum : (∑ i, sine d w j i) = Frames.B d w := by
  rw [← Equiv.sum_comp (Fintype.equivFin (active d w j)) (sine d w j)]
  simp only [sine, Equiv.symm_apply_apply]
  cases j
  · exact HighTilt.sum_sine d w true
  · exact HighTilt.sum_sine d w false

def κ := v.g*(v.t + WeakNoise.variance k v b)

def oldVariance := K0 v.g v.s v.t + k.θ

def newVariance := P0 v.g v.s + k.θ + κ k v b

def increment (i : Fin (count d w j)) :=
  v.g*(WeakNoise.variance k v b - v.g*P0 v.g v.s*sine d w j i - 1)

theorem κ_pos (hv : Valid v δ) : 0 < κ k v b :=
  mul_pos hv.hg (WeakNoise.positive k v b hv)

theorem old_pos (hv : Valid v δ) : 0 < oldVariance k v := by
  have hp : 0 < P0 v.g v.s := div_pos (by
    linarith only [hv.hδ,(abs_lt.mp hv.near.s_close).1,exp_one_gt_two]) hv.hg
  have := hv.hg
  have := hv.near.t_lo
  have := k.θ_nonneg
  unfold oldVariance K0
  positivity

theorem new_pos (hv : Valid v δ) : 0 < newVariance k v b :=
  add_pos (pos_of_mul_pos_right (one_pos.trans_le
    (TwoRows.references k v hv false).1) hv.hg.le) (κ_pos k v b hv)

theorem increment_nonneg (hv : Valid v δ) (i : Fin (count d w j)) :
    0 ≤ increment d w j k v b i := by
  have hs : 0 < v.s := by linarith only [hv.hδ,(abs_lt.mp hv.near.s_close).1,exp_one_gt_two]
  have hl := WeakNoise.extra_le k v b hv
  unfold WeakNoise.extra at hl
  have h := mul_le_mul_of_nonneg_left (sine_bounds d w j i).2 hs.le
  unfold increment P0
  rw [mul_div_cancel₀ _ hv.hg.ne']
  exact mul_nonneg hv.hg.le (by linarith only [hl,h,b.H_pos,b.D_ge,hv.hg])

theorem variance_sum (i : Fin (count d w j)) :
    oldVariance k v + increment d w j k v b i =
      newVariance k v b - v.g^2*P0 v.g v.s*sine d w j i := by
  unfold oldVariance newVariance increment κ K0
  ring

end Six.MeanDegrade
