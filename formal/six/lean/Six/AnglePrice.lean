import Six.PhasePrice
import Six.Near
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Cancellation of the moment terms in the three weighted estimates.
The unprimed variances use the sender's own frame. The primed variances
are computed in the direct frame. -/
noncomputable section
namespace Six.AnglePrice

open Real Filter Topology PhasePrice

structure Moments where
  p : ℝ
  b : ℝ
  pi : ℝ
  e : ℝ
  l : ℝ
  Δ : ℝ

def Moments.pp (i : Moments) := i.p - i.Δ
def Moments.bp (i : Moments) := i.b + i.Δ

def full (g s t z p : ℝ) (i j : Moments) :=
  (i.p+g*j.bp)/K0 g s t + (i.b+g*j.pp)/PhasePrice.H g s t +
    (i.pi+g*j.pi)/(g*Ls g z) + (i.l+g*j.l)/KL g p

def second (g s r p : ℝ) (i j : Moments) :=
  i.pp/(P0 g s+g) + j.pp/C g s + (i.e+g*j.e)/As g r + (i.l+g*j.l)/KL g p

def main (g s t z r p : ℝ) (i j : Moments) :=
  (i.pp+g*j.b)/K0 g s t + (i.l+g*j.l)/KL g p + j.p/C g s + (i.e+j.pi)/Bs g z r

def clean (g s r p : ℝ) (i : Moments) :=
  i.pp/C g s + i.l/CL p + i.e/Cs g r

def charge (g α₀ α : ℝ) (i : Moments) :=
  α₀*g*(i.p+i.b) + α₀*i.pi + α*g*i.l

def delta (g a K₀ H C : ℝ) :=
  a*(1/K₀-1/H) + (1-2*a)*(1/C-g/K₀)

variable {g α₀ α h z r s t p a δ : ℝ}

lemma C_eq (hg : 0 < g) (s : ℝ) : C g s = (s+g)/g := by
  unfold C P0
  field_simp
  ring

lemma K0_eq (hg : 0 < g) (s t : ℝ) : K0 g s t = Zs g s t/g := by
  unfold K0 Zs P0
  field_simp

lemma P0_eq (hg : 0 < g) (s : ℝ) : P0 g s+g = (s+g^2)/g := by
  unfold P0
  field_simp

lemma single_coefficients (hg : 0 < g) (ha : a = g*h)
    (hs : Stationary g α₀ h z r s t) :
    (1-a)/K0 g s t + a*g/PhasePrice.H g s t + a/(P0 g s+g) - a/C g s - α₀*g = 0 ∧
    (1-a)*g/K0 g s t + a/PhasePrice.H g s t - α₀*g = 0 := by
  rw [ha, K0_eq hg, P0_eq hg, PhasePrice.H_eq hg.ne', C_eq hg]
  simp only [div_div_eq_mul_div]
  constructor
  · rw [hs.s_eq]
    ring
  · rw [hs.t_eq]
    ring

lemma shared_coefficients (hg : 0 < g) (ha : a = g*h)
    (hs : Stationary g α₀ h z r s t) :
    a*(1+g)/(g*Ls g z) + (1-2*a)/Bs g z r - α₀ = 0 ∧
    a*(1+g)/As g r + (1-2*a)/Bs g z r - 1/Cs g r = 0 := by
  rw [ha, Bs_eq, As_eq, Ls, mul_div_cancel₀ _ hg.ne', Cs]
  constructor
  · rw [hs.z_eq]
    ring
  · rw [mul_assoc g h, mul_div_mul_left _ _ hg.ne']
    linear_combination -hs.r_eq

lemma low_coefficient (hl : α*g*((1+g)*p+g)*(1+p)=1) :
    (1+g)/KL g p - 1/CL p - α*g = 0 := by
  have hh : α*g*KL g p*CL p = 1 := by unfold KL CL; linear_combination hl
  have hn := mul_ne_zero_iff.mp (hh.trans_ne one_ne_zero)
  have hc := hn.2
  have hk := (mul_ne_zero_iff.mp hn.1).2
  field_simp
  unfold KL CL
  linear_combination -hl

/-- All five moment coefficients vanish at the stationary powers.
The low block may use a different power slope. -/
theorem coefficients (hg : 0 < g) (ha : a = g*h) (hs : Stationary g α₀ h z r s t)
    (hl : α*g*((1+g)*p+g)*(1+p)=1) :
    (1-a)/K0 g s t + a*g/PhasePrice.H g s t + a/(P0 g s+g) - a/C g s - α₀*g = 0 ∧
    (1-a)*g/K0 g s t + a/PhasePrice.H g s t - α₀*g = 0 ∧
    a*(1+g)/(g*Ls g z) + (1-2*a)/Bs g z r - α₀ = 0 ∧
    a*(1+g)/As g r + (1-2*a)/Bs g z r - 1/Cs g r = 0 ∧
    (1+g)/KL g p - 1/CL p - α*g = 0 := by
  obtain ⟨hp,hb⟩ := single_coefficients hg ha hs
  obtain ⟨hpi,he⟩ := shared_coefficients hg ha hs
  exact ⟨hp,hb,hpi,he,low_coefficient hl⟩

/-- Group the rotation coefficient into the three reciprocal differences
with a common sign. -/
theorem delta_eq (hg : 0 < g) (ha : a = g*h) (hs : Stationary g α₀ h z r s t) :
    delta g a (K0 g s t) (PhasePrice.H g s t) (C g s) =
      (1-a)*(1/C g s-1/K0 g s t) + a*(1/K0 g s t-1/(P0 g s+g)) +
      a*g*(1/K0 g s t-1/PhasePrice.H g s t) := by
  obtain ⟨hp,hb⟩ := single_coefficients hg ha hs
  unfold delta
  linear_combination hp-hb

/-- Weighted moments over both receivers. Restoring the original frame
leaves just the cost of the total power lost under rotation. -/
theorem cancellation (hg : 0 < g) (ha : a = g*h) (hs : Stationary g α₀ h z r s t)
    (hl : α*g*((1+g)*p+g)*(1+p)=1) (i j : Moments) :
    a*(full g s t z p i j + full g s t z p j i) +
    a*(second g s r p i j + second g s r p j i) +
    (1-2*a)*(main g s t z r p i j + main g s t z r p j i) -
    (clean g s r p i + clean g s r p j) - (charge g α₀ α i + charge g α₀ α j) =
    delta g a (K0 g s t) (PhasePrice.H g s t) (C g s) * (i.Δ+j.Δ) := by
  obtain ⟨hp, hb, hpi, he, hL⟩ := coefficients hg ha hs hl
  unfold full second main clean charge delta Moments.pp Moments.bp
  linear_combination (i.p-i.Δ+j.p-j.Δ)*hp + (i.b+i.Δ+j.b+j.Δ)*hb +
    (i.pi+j.pi)*hpi + (i.e+j.e)*he + (i.l+j.l)*hL

lemma first_term {V W : ℝ} (hg : 0 < g) (ha : a ≤ 1/2)
    (hV : 0 < V) (hW : 0 < W) (hvw : 1/2 ≤ V-W) (hmax : g*V ≤ 5) :
    (1-a)*(1/V-1/W) ≤ -(1/100)*g^2 := by
  have hw : g*W ≤ 5 := (mul_le_mul_of_nonneg_left (by linarith : W ≤ V) hg.le).trans hmax
  have hp := mul_le_mul hmax hw (by positivity) (by norm_num)
  have hlo := mul_le_mul (by linarith : (1:ℝ)/2 ≤ 1-a) hvw (by norm_num) (by linarith)
  apply (mul_le_mul_iff_left₀ (mul_pos hV hW)).mp
  rw [mul_assoc, show (1/V-1/W)*(V*W) = W-V by field_simp]
  linarith only [hp,hlo]

/-- Fixed constants suffice throughout the neighborhood. In particular
the sign does not depend on equality of the two stationary prices. -/
theorem delta_bound (hg : 0 < g) (hg' : g < 1/100)
    (hnear : Near δ g α₀ h z r s t) (hδ : δ ≤ 1/100) (ha : a = g*h) :
    delta g a (K0 g s t) (PhasePrice.H g s t) (C g s) ≤ -(1/100)*g^2 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hnear.s_close
  have hs : 1 < s := by linarith only [hl, hδ, exp_one_gt_two]
  have hs' : s < 4 := by linarith only [hu, hδ, exp_one_lt_three]
  have hpos : 0 < h := by linarith only [hnear.h_lo, hδ]
  have hhi : h < 3 := by linarith only [hnear.h_hi,hδ, exp_one_lt_three]
  have hapos : 0 < a := ha.symm ▸ mul_pos hg hpos
  have ha' : a ≤ 1/2 := by
    rw [ha]
    linarith only [mul_lt_mul_of_pos_left hhi hg, hg']
  have ht := hnear.t_lo
  have hp : 10 < P0 g s := by
    rw [P0, lt_div_iff₀ hg]
    linarith
  have hq : 0 < P0 g s + g := by linarith
  have hk : P0 g s+g ≤ K0 g s t := by unfold K0; nlinarith
  have hd : 1/2 ≤ C g s - K0 g s t := by
    unfold C K0
    linarith only [mul_le_mul_of_nonneg_left hnear.t_hi hg.le,hg']
  have hH : 0 < PhasePrice.H g s t := by rw [PhasePrice.H_eq hg.ne']; linarith
  have hHK : PhasePrice.H g s t ≤ K0 g s t := by
    rw [PhasePrice.H_eq hg.ne']
    linarith only [hs',hg',hnear.t_hi,hp,hk,hg]
  have hC : 0 < C g s := by unfold C; linarith
  have hC' : g*C g s ≤ 5 := by
    rw [C_eq hg, mul_div_cancel₀ _ hg.ne']
    linarith
  have h2 := mul_nonpos_of_nonneg_of_nonpos hapos.le
    (sub_nonpos.mpr (one_div_le_one_div_of_le hq hk))
  have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hapos hg).le
    (sub_nonpos.mpr (one_div_le_one_div_of_le hH hHK))
  rw [delta_eq hg ha hnear.stationary]
  exact (add_le_of_nonpos_right h3).trans ((add_le_of_nonpos_right h2).trans
    (first_term hg ha' hC (hq.trans_le hk) hd hC'))

/-- Divergence cost of one paired coordinate with variance at most 5/2
when the reference variance is three. -/
def cost : ℝ := 5/6 - 1 - log (5/6)

theorem cost_pos : 0 < cost := by
  exact sub_pos.mpr (log_lt_sub_one_of_pos (by norm_num) (by norm_num))

/-- Sum the two geometric estimates before applying the negative
coefficient. The losses D₁,D₂ can be replaced by any upper bounds on
the corresponding marginal divergences. -/
theorem angle {d Δ₁ Δ₂ B D₁ D₂ G₁ G₂ : ℝ} (hg : 0 < g) (hd : d ≤ -(1/100)*g^2)
    (hi : 0 ≤ Δ₁) (hj : 0 ≤ Δ₂)
    (hi' : (B-D₁/cost)/2 ≤ g*Δ₁) (hj' : (B-D₂/cost)/2 ≤ g*Δ₂)
    (hiG : D₁ ≤ G₁) (hjG : D₂ ≤ G₂) :
    d*(Δ₁+Δ₂) ≤ -(1/100)*g*B + (1/(200*cost))*g*(G₁+G₂) := by
  have hD₁ := div_le_div_of_nonneg_right hiG cost_pos.le
  have hD₂ := div_le_div_of_nonneg_right hjG cost_pos.le
  have hc : B - (G₁+G₂)/(2*cost) ≤ g*(Δ₁+Δ₂) := by
    rw [div_mul_eq_div_div_swap,add_div]
    linarith only [hi', hj', hD₁, hD₂]
  have hh := mul_le_mul_of_nonneg_left hc hg.le
  apply (mul_le_mul_of_nonneg_right hd (add_nonneg hi hj)).trans
  linear_combination hh/100

end Six.AnglePrice
