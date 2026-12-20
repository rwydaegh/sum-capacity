import Six.HighWide
import Six.SyncComplement

/-! # Clock parameters before the choice of power or dimension -/

noncomputable section
namespace Six.SyncJoin.Setup

open Real Sync SyncComplement Set Filter
open scoped Topology

structure Calibration (B R : ℝ) where
  base : Base
  margin : Margin base
  bound : ∀ z ∈ wideLevels, |bump (log z)| ≤ base.G
  size : B^2+2*B ≤ base.B
  profile : jointFactor R ≤ base.J
  large : 128 < base.K₀
  accel : ∀ w ∈ wide, margin.lam*bump w ≤ 1/10

theorem calibrate (B R : ℝ) : Nonempty (Calibration B R) := by
  obtain ⟨G,hG,hb⟩ := exists_bump_bound wide_compact wide_pos
  let c : Base := ⟨max 0 (B^2+2*B),max 1 (jointFactor R),256,G,le_max_left _ _,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),by norm_num,hG⟩
  have hp : 0 < 1+G := by linarith
  obtain ⟨m,hm⟩ := choose_margin c (show 0 < (1/10)/(1+G) by positivity)
  refine ⟨⟨c,m,hb,le_max_right _ _,le_max_right _ _,by change (128:ℝ) < 256; norm_num,?_⟩⟩
  intro w hw
  have h := hb _ (wide_exp hw)
  rw [log_exp] at h
  have ha := (lt_div_iff₀ hp).mp hm
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) m.hlam.le).trans
    (by linarith only [m.hlam,ha])

namespace Calibration

variable {B R : ℝ} (C : Calibration B R)
def ε := C.margin.c * exp 1/4

theorem ε_pos : 0 < C.ε :=
  div_pos (mul_pos C.margin.c_pos (exp_pos 1)) (by norm_num)

theorem ε_small : C.ε < 1 := by
  have he := mul_lt_mul_of_pos_right C.margin.gap.1 (exp_pos 1)
  rw [sub_mul,inv_mul_cancel₀ (exp_ne_zero _)] at he
  unfold ε
  linarith only [he]

def accuracy := choose_accuracy C.margin C.ε_pos C.ε_small

end Calibration
end Six.SyncJoin.Setup
