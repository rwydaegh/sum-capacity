import Six.CrossWeakAllocation

/-! # The unused noise and the receiver noise increments are positive -/

noncomputable section
namespace Six.CrossWeak

open Real Comparison PhasePrice WeakNoise Filter
open scoped Topology

variable (k : Constants) (v : Reference) (b : Heats) {δ : ℝ}

local notation "A" => dA k v b
local notation "E" => dE v b
local notation "V" => variance k v b
local notation "t" => b.d/2
local notation "P" => P0 v.g v.s

def Fits (g : ℝ) : Prop := 3 * g^2 * (b.D + 19) < t ∧ 12 * g < t

theorem fits_eventually : ∀ᶠ g : ℝ in 𝓝[>] 0, Fits b g := by
  have ht : 0 < t := half_pos (mul_pos (exp_pos _) b.η_pos)
  have hc : Continuous (fun g : ℝ => 3 * g^2 * (b.D + 19)) := by fun_prop
  have hd : Continuous (fun g : ℝ => 12 * g) := by fun_prop
  have he := (hc.continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds (by simpa using ht :
    3 * (0 : ℝ)^2 * (b.D + 19) < t))
  have hf := (hd.continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds (by simpa using ht :
    12 * (0:ℝ) < t))
  exact (he.and hf).filter_mono nhdsWithin_le_nhds

theorem weak_floor (hv : Valid v δ) {s : ℝ} (hs : s^2 ≤ 1) :
    1 ≤ V - v.s * s^2 := by
  have h := extra_le k v b hv
  unfold extra at h
  have hp : 0 ≤ v.s := by linarith only [hv.hδ,(abs_lt.mp hv.near.s_close).1,exp_one_gt_two]
  linarith only [h, b.D_ge, b.H_pos, hv.hg, mul_le_mul_of_nonneg_left hs hp]

theorem leftB_floor (hv : Valid v δ) {c : ℝ} (hc : c^2 ≤ 1) :
    b.D + 5 ≤ leftB k v b c := by
  have hp := main_pos v hv
  have hg := hv.hg
  have ht := k.θ_nonneg
  have he := mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ v.g * (k.θ + 2 * (P + k.θ)))
  rw [leftB, VB, variance_eq k v b hv.hg, usedB]
  linarith only [he, signal_reference v hv, mul_le_mul_of_nonneg_left k.θ_le hg.le]

theorem leftA_pos (hv : Valid v δ) (hf : Fits b v.g) : 0 < leftA k v b := by
  have hd : 0 ≤ v.t + V := (positive k v b hv).le
  have hg := hv.hg.le
  have h := mul_le_mul (mul_le_mul_of_nonneg_right (dA_bound k v b hv) hg)
    (uniform k v b hv) hd (by positivity)
  unfold leftA
  linarith only [h,hf.1,mul_nonneg (sq_nonneg (A)) k.θ_nonneg]

theorem x_le (hv : Valid v δ) : v.g * v.r ≤ 1 := by
  linarith only [mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le, hv.hg']

theorem leftE_pos (hv : Valid v δ) (hf : Fits b v.g) : 0 < leftE v b := by
  have h := restoreE v b hv (sq_sqrt hv.hg.le)
  rw [sq_sqrt hv.hg.le] at h
  linarith only [h, hf.2, dE_bound v b hv, mul_le_mul_of_nonneg_left
    (x_le v hv) (sq_nonneg (E)), mul_le_mul_of_nonneg_left (ell_bounds b).2 hv.hg.le]

theorem VB_increment (hv : Valid v δ) : v.g < VB k v b := by
  have h := extra_le k v b hv
  unfold extra at h
  unfold VB
  linarith only [h,b.D_ge,b.H_pos]

theorem VA_increment (hv : Valid v δ) (hf : Fits b v.g) {h : ℝ} (hh : 1 ≤ h) :
    A^2 * v.g < VA k v b h := by
  rw [← splitA]
  exact lt_add_of_le_of_pos
    (le_mul_of_one_le_right (mul_nonneg (sq_nonneg (A)) hv.hg.le) hh)
    (leftA_pos k v b hv hf)

theorem VE_increment (hv : Valid v δ) (hf : Fits b v.g) :
    E^2 * v.g < VE v b := by
  have h : E^2 ≤ 2 * exp 1 * b.ell - E^2 * (v.g * v.r) := by
    linarith only [dE_bound v b hv, hv.hg', (ell_bounds b).1,
      mul_le_mul_of_nonneg_left (x_le v hv) (sq_nonneg (E))]
  rw [← splitE, mul_comm (E^2)]
  exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left h hv.hg.le) (leftE_pos v b hv hf)

end Six.CrossWeak
