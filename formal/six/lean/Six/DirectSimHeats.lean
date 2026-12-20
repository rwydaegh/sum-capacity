import Six.DirectSimTarget

/-! Variance margins at the two scales of the transport argument. -/
noncomputable section
namespace Six.DirectSim

open Letters.Channel Comparison Comparison.TwoRows Real Filter
open scoped Topology

variable (v : Reference) (k : Constants) (b : Heats) {δ : ℝ}

/-- The two positive scales. The private denominator is g(P₀ + θ),
the shared denominator is z - g²r. -/
def factor (shared : Bool) := √(exp 1 * b.ell * v.g / interference k v shared)

theorem factor_bounds (hv : Valid v δ) (i : Bool) :
    0 < factor v k b i ∧ (factor v k b i)^2 ≤ 3*v.g := by
  have hm := (references k v hv i).1
  have hm' : 0 < interference k v i := zero_lt_one.trans_le hm
  have h := b.ell_pos
  have h' : b.ell ≤ 1 := by unfold Heats.ell; linarith only [b.η_pos]
  have hg := hv.hg
  have hnum : 0 < exp 1 * b.ell * v.g := by positivity
  unfold factor
  rw [sq_sqrt (div_pos hnum hm').le]
  refine ⟨by positivity, (div_le_iff₀ hm').mpr ?_⟩
  have he : exp 1 * b.ell ≤ 3 :=
    (mul_le_of_le_one_right (exp_pos 1).le h').trans exp_one_lt_three.le
  exact (mul_le_mul_of_nonneg_right he hg.le).trans (le_mul_of_one_le_right (by positivity) hm)

theorem factor_private (hv : Valid v δ) :
    (factor v k b false)^2 = exp 1*b.ell / (PhasePrice.P0 v.g v.s+k.θ) := by
  have hm := (references k v hv false).1
  have hp : 0 < interference k v false := zero_lt_one.trans_le hm
  have hg := hv.hg
  have hl := b.ell_pos
  unfold factor
  rw [sq_sqrt (by positivity)]
  change _ / (v.g * (PhasePrice.P0 v.g v.s+k.θ)) = _
  rw [mul_comm v.g, mul_div_mul_right _ _ hg.ne']

theorem factor_shared (hv : Valid v δ) :
    (factor v k b true)^2 = exp 1*b.ell*v.g / (v.z-v.g^2*v.r) := by
  have hm := (references k v hv true).1
  have hp : 0 < interference k v true := zero_lt_one.trans_le hm
  have hg := hv.hg
  have hl := b.ell_pos
  exact sq_sqrt (div_nonneg (by positivity) hp.le)

theorem margin_eventually : ∀ᶠ g : ℝ in 𝓝[>] 0, 3*g*(b.D+5) ≤ b.d/2 := by
  have hc : Continuous (fun g : ℝ => 3*g*(b.D+5)) := by fun_prop
  have hh : 3*(0:ℝ)*(b.D+5) < b.d/2 := by
    simp only [mul_zero,zero_mul]
    exact half_pos (mul_pos (exp_pos 1) b.η_pos)
  exact (hc.continuousAt.eventually (gt_mem_nhds hh)).mono
    (fun _ h => le_of_lt h) |>.filter_mono nhdsWithin_le_nhds

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)

theorem weak_margin (hv : Valid v δ) (i : Fin (Fintype.card (weak d w j))) :
    b.D+4 ≤ weakHeat d w j v k b i := by
  have hs : 0 ≤ v.s := by linarith only [hv.hδ,(abs_lt.mp hv.near.s_close).1,exp_one_gt_two]
  let r := ((Fintype.equivFin (weak d w j)).symm i).val.1.val
  have hh : (Frames.s r)^2 ≤ 1 := by
    linarith only [(Frames.s_c r).2.2,sq_nonneg (Frames.c r)]
  have he := WeakNoise.extra_le k v b hv
  unfold WeakNoise.extra at he
  unfold weakHeat
  linarith only [he,hv.hg,mul_le_of_le_one_right hs hh]

theorem high_margin {a c t : ℝ}
    (ha : a^2*(b.D+4) ≤ t+a^2*k.θ)
    (hc : c^2*(b.D+4+v.g*v.r) ≤ t)
    (i : Fin (Fintype.card (FrameLabel.parts d w (!j)))) :
    (scale d w j a c i)^2*(b.D+4) ≤ highHeat d w j v k a c t i := by
  unfold scale highHeat
  split
  · linarith only [hc]
  · exact ha

theorem scalar_margins (hv : Valid v δ) {a c t : ℝ} (ha : a^2 ≤ 3*v.g) (hc : c^2 ≤ 3*v.g)
    (ht : 3*v.g*(b.D+5) ≤ t) :
    a^2*(b.D+4) ≤ t+a^2*k.θ ∧ c^2*(b.D+4+v.g*v.r) ≤ t := by
  have hB : 0 ≤ b.D+5 := by linarith only [b.H_pos,b.D_ge]
  have hx : v.g*v.r ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le,hv.hg']
  constructor
  · linarith only [ht,mul_le_mul_of_nonneg_right ha hB,sq_nonneg a,
      mul_nonneg (sq_nonneg a) k.θ_nonneg]
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hx] : b.D+4+v.g*v.r ≤ b.D+5)
      (sq_nonneg c)).trans ((mul_le_mul_of_nonneg_right hc hB).trans ht)

end Six.DirectSim
