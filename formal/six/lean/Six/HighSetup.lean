import Six.HighPower
import Six.HighSchedule
import Six.MeanDegradeDrawn

/-! # The common schedule on each of the two measured pilot spaces -/

noncomputable section
namespace Six.MeanDegrade

open Real Comparison Letters.Channel SyncJoin SyncComplement
open scoped Topology

variable {B R : ℝ} {C : Setup.Calibration B R} (u : Setup.Schedule C)
  {k : Constants} {v : Reference} {b : Heats} {δ : ℝ}
  {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
  (w : ℝ) (j : Bool) (x : Word n) (hv : Valid v δ)
  (h : Limits k v b u.M (min u.δ u.T) C.margin)

def clocks : Setup (pilotSize d w j) (highSize d w j) where
  P i := FramePilotRef.powerAt x d w j v (FramePilotRef.power d w j v) i + k.θ
  t i := noises d w j k v b i + 2*heat (largest k v b)
  T := u.T
  d := b.d
  q := b.q
  hp i := u.hM.trans_le (power_floor k v b d w j x h i)
  ht i := add_pos (noise_bounds d w j k v b hv i).1 (mul_pos zero_lt_two h.warm)
  htT i := (add_le_add (noise_bounds d w j k v b hv i).2 (le_refl _)).trans_lt
    (h.start.trans_le (min_le_right _ _))
  hd := mul_pos (exp_pos _) b.η_pos
  hdq := mul_le_mul_of_nonneg_left (by linarith only [b.η_le] : b.η₀ ≤ 1-b.η₀) (exp_pos _).le

theorem clocks_fit (he : b.η₀ < u.δ/exp 1) : u.Fits (clocks u d w j x hv h) := by
  refine ⟨power_floor k v b d w j x h,?_,?_,b.qd,rfl⟩
  · intro i
    exact (add_le_add (noise_bounds d w j k v b hv i).2 (le_refl _)).trans_lt
      (h.start.trans_le (min_le_left _ _))
  · change exp 1*b.η₀ < u.δ
    rw [mul_comm]
    exact (lt_div_iff₀ (exp_pos 1)).mp he

end Six.MeanDegrade
