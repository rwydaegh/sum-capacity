import Six.WeakJoint

/-! # The two scales of the heated high observation -/

noncomputable section
namespace Six.CrossWeak

open Real Comparison Comparison.TwoRows PhasePrice

variable (k : Constants) (v : Reference) (b : Heats) {δ : ℝ}

def dA := √(exp 1 * b.ell / (P0 v.g v.s + k.θ))
def dE := √(exp 1 * b.ell * v.g / (v.z - v.g^2 * v.r))

theorem main_pos (hv : Valid v δ) : 0 < P0 v.g v.s := by
  exact div_pos (by linarith only [hv.hδ, (abs_lt.mp hv.near.s_close).1, exp_one_gt_two]) hv.hg

theorem shared_lower (hv : Valid v δ) : 1 ≤ v.z - v.g^2 * v.r :=
  (by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le) hv.hg.le
    linarith only [hm, hv.hδ, (abs_lt.mp hv.near.z_close).1, exp_one_gt_two,
      mul_lt_mul_of_pos_left hv.hg' hv.hg, hv.hg'])

theorem dA_pos (hv : Valid v δ) : 0 < dA k v b :=
  sqrt_pos.mpr (div_pos (mul_pos (exp_pos _) b.ell_pos)
    (add_pos_of_pos_of_nonneg (main_pos v hv) k.θ_nonneg))

theorem dE_pos (hv : Valid v δ) : 0 < dE v b :=
  sqrt_pos.mpr (div_pos (mul_pos (mul_pos (exp_pos _) b.ell_pos) hv.hg)
    (zero_lt_one.trans_le (shared_lower v hv)))

theorem dA_sq (hv : Valid v δ) :
    dA k v b ^ 2 = exp 1 * b.ell / (P0 v.g v.s + k.θ) :=
  sq_sqrt (sqrt_pos.mp (dA_pos k v b hv)).le

theorem dE_sq (hv : Valid v δ) :
    dE v b ^ 2 = exp 1 * b.ell * v.g / (v.z - v.g^2 * v.r) :=
  sq_sqrt (sqrt_pos.mp (dE_pos v b hv)).le

theorem dA_identity (hv : Valid v δ) :
    dA k v b ^ 2 * (P0 v.g v.s + k.θ) = exp 1 * b.ell := by
  rw [dA_sq k v b hv, div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg
    (main_pos v hv) k.θ_nonneg).ne']

theorem dE_identity (hv : Valid v δ) :
    dE v b ^ 2 * (v.z - v.g^2 * v.r) = exp 1 * b.ell * v.g := by
  rw [dE_sq v b hv, div_mul_cancel₀ _ (zero_lt_one.trans_le (shared_lower v hv)).ne']

theorem ell_bounds : 1 ≤ exp 1 * b.ell ∧ exp 1 * b.ell ≤ 3 := by
  unfold Heats.ell
  constructor
  · linarith only [exp_one_gt_two, mul_le_mul_of_nonneg_left b.η_le (exp_pos 1).le]
  · linarith only [exp_one_lt_three, mul_nonneg (exp_pos 1).le b.η_pos.le]

theorem dA_bound (hv : Valid v δ) : dA k v b ^ 2 ≤ 3 * v.g := by
  rw [dA_sq k v b hv, div_le_iff₀ (add_pos_of_pos_of_nonneg
    (main_pos v hv) k.θ_nonneg)]
  have he : 1 ≤ v.g * (P0 v.g v.s + k.θ) := (references k v hv false).1
  linarith only [he, (ell_bounds b).2]

theorem dE_bound (hv : Valid v δ) : dE v b ^ 2 ≤ 3 * v.g := by
  rw [dE_sq v b hv, div_le_iff₀ (zero_lt_one.trans_le (shared_lower v hv))]
  linarith only [mul_le_mul_of_nonneg_right (ell_bounds b).2 hv.hg.le,
    mul_le_mul_of_nonneg_left (shared_lower v hv) hv.hg.le]

theorem expansion_bound (hv : Valid v δ) {a : ℝ} (ha : a^2 = v.g) :
    (a / dA k v b)^2 ≤ 4 := by
  have h := mul_le_mul_of_nonneg_left k.θ_le hv.hg.le
  rw [div_pow,ha,dA_sq k v b hv,div_div_eq_mul_div,div_le_iff₀ (mul_pos (exp_pos _) b.ell_pos),
    mul_add,P0,mul_div_cancel₀ _ hv.hg.ne']
  linarith only [h, hv.hg', hv.hδ, (abs_lt.mp hv.near.s_close).2,
    exp_one_lt_three, (ell_bounds b).1]

end Six.CrossWeak
