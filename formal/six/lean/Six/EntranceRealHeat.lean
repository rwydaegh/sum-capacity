import Six.Comparison
import Six.FineDecayBlocks

/-! The two physical residual variances on the entrance path. The
E-coordinate signal has reference power g r (1 + g). Its Gaussian
noise has variance g at the start. Only the B coordinates lose the
pilot variance. -/

noncomputable section
namespace Six.EntranceReal

open Set Real Comparison Comparison.TwoRows

variable (k : Constants) (v : Reference) (b : Heats) {δ u : ℝ}

/-- The residual signal reference, excluding fresh Gaussian noise. -/
def offset (l : Bool) := if l then v.g * v.r * (1+v.g) else 0

def initial (l : Bool) := if l then v.g else v.g*(1-k.θ)

def target (u : ℝ) (l : Bool) :=
  EulerPath.T (base v l) (TwoRows.noise k v l) (speed k v b l) u

def rate (u : ℝ) (l : Bool) :=
  EulerPath.speed (base v l) (TwoRows.noise k v l) (speed k v b l) u

/-- Gaussian noise variance in the actual experiment. -/
def variance (u : ℝ) (l : Bool) := target k v b u l - offset v l

theorem initial_eq (l : Bool) :
    offset v l + initial k v l = TwoRows.noise k v l := by
  cases l <;> simp [offset, initial, TwoRows.noise, PhasePrice.As, PhasePrice.Cs]
  ring

theorem target_one (l : Bool) : target k v b 1 l = TwoRows.noise k v l := by
  simp [target, EulerPath.T, EulerPath.beta]

theorem variance_one : variance k v b 1 = initial k v := by
  ext l
  rw [variance, target_one, ← initial_eq]
  ring

theorem target_eq (u : ℝ) (l : Bool) :
    offset v l + variance k v b u l = target k v b u l := by
  unfold variance
  ring

theorem derivative (u : ℝ) (l : Bool) :
    HasDerivAt (fun t => variance k v b t l) (-rate k v b u l) u :=
  (EulerPath.T_deriv _ _ _ _).sub_const _

variable (m : Smoothing k b) (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)

include hv in
theorem offset_bounds (l : Bool) : 0 ≤ offset v l ∧ offset v l ≤ 6*v.g := by
  have hp := hv.hg
  have h₀ : 0 ≤ v.r := by linarith only [hv.near.r_lo]
  cases l
  · exact ⟨le_rfl, by simpa [offset] using (show 0 ≤ 6*v.g by positivity)⟩
  · change 0 ≤ v.g * v.r * (1+v.g) ∧ v.g * v.r * (1+v.g) ≤ 6*v.g
    have h₁ := mul_le_mul_of_nonneg_left hv.near.r_hi hp.le
    have h₂ := mul_le_mul_of_nonneg_left (show 1+v.g ≤ 2 by linarith only [hv.hg']) (mul_nonneg hp.le h₀)
    exact ⟨by positivity,by linarith only [h₁,h₂]⟩

include hv m in
theorem initial_bounds (l : Bool) : 0 < initial k v l ∧ initial k v l ≤ v.g := by
  cases l
  · exact ⟨mul_pos hv.hg (by linarith only [m.pilot_small] : 0 < 1-k.θ),
      mul_le_of_le_one_right hv.hg.le (sub_le_self 1 k.θ_nonneg)⟩
  · exact ⟨hv.hg,le_rfl⟩

include hv hg m in
theorem rate_lower (hu : u ∈ Icc b.ell 1) (l : Bool) : 1/4 ≤ rate k v b u l := by
  obtain ⟨hm,ha,ha',hb⟩ := references k v hv l
  have hp : 1 ≤ base v l := by linarith only [hb,hm,ha]
  obtain ⟨hs,hs'⟩ := speeds k v b hv hg l
  have hu' := (EulerPath.beta_bounds hs hs' m.width hu).1
  exact (show 1/4 ≤ base v l / 4 by linarith only [hp]).trans
    (EulerPath.speed_lower (zero_lt_one.trans_le hp)
      (by linarith only [hp,ha',hg,m.width]) hs hu')

include hv hg m in
theorem variance_decrease (l : Bool) :
    AntitoneOn (fun t => variance k v b t l + t/4) (Icc b.ell 1) := by
  have hd (t : ℝ) : HasDerivAt (fun w => variance k v b w l + w/4)
      (-rate k v b t l + 1/4) t :=
    (derivative k v b t l).add ((hasDerivAt_id' t).div_const 4)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t _ => (hd t).continuousAt.continuousWithinAt
  · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [(hd t).deriv]
  linarith only [rate_lower k v b m hv hg (interior_subset ht) l]

include hv hg m in
theorem variance_anti (l : Bool) :
    AntitoneOn (fun t => variance k v b t l) (Icc b.ell 1) := by
  intro u hu t ht h
  linarith only [variance_decrease k v b m hv hg l hu ht h,h]

include hv hg m in
theorem variance_lower (hu : u ∈ Icc b.ell 1) (l : Bool) :
    initial k v l + (1-u)/4 ≤ variance k v b u l := by
  have h₁ : 1 ∈ Icc b.ell 1 := ⟨hu.1.trans hu.2,le_rfl⟩
  have h := variance_decrease k v b m hv hg l hu h₁ hu.2
  dsimp only at h
  rw [variance_one] at h
  linarith only [h]

include hv hg m in
theorem variance_pos (hu : u ∈ Icc b.ell 1) (l : Bool) :
    0 < variance k v b u l :=
  (add_pos_of_pos_of_nonneg (initial_bounds k v b m hv l).1
    (div_nonneg (sub_nonneg.mpr hu.2) (by norm_num : (0:ℝ) ≤ 4))).trans_le
      (variance_lower k v b m hv hg hu l)

include hv hg m in
theorem late_heat (hu : u ∈ Icc b.ell (1-b.η₀)) (l : Bool) :
    initial k v l + b.η₀/4 ≤ variance k v b u l := by
  have hu' : u ∈ Icc b.ell 1 := ⟨hu.1,by linarith only [hu.2,b.η_pos]⟩
  linarith only [hu.2,variance_lower k v b m hv hg hu' l]

end Six.EntranceReal
