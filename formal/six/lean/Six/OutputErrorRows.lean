import Six.OutputErrorDirect
import Six.FrameResidual

/-! # The complete rate estimate from the two pilot-dependent terms

The conditional unit-noise divergence and the partner cost are computed
here. Only the prediction of B and the entropy along the amplitude
path still need input from the experiment with the disclosed pilot.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice Frames TerminalRows FrameBridge Letters.Channel Filter
open scoped Topology

def rate (θ u γ K₁ K₂ : ℝ) :=
  27/(1-(θ+u)) + directRate θ K₁ + ampRate γ K₂ + 12

theorem small_gain {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 6*√g ≤ θ := by
  have hc : Continuous (fun g : ℝ => 6*√g) := by fun_prop
  have h : ∀ᶠ g : ℝ in 𝓝 0, 6*√g < θ :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hθ))
  exact (h.mono fun _ hx => hx.le).filter_mono nhdsWithin_le_nhds

variable {n : ℕ} (y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (a : Planes.Decomposition P Q) (r : Bool)
    {k : Constants} {v : Reference} {f : Frame} {i j : Row}
    {δ u K₁ K₂ E A t : ℝ}

local notation "ww" => width k v.g
local notation "T" => lowCost y a ww r v
local notation "Z" => innovation a ww (!r) k v
local notation "b" => bSq a ww

theorem err (hv : Valid v δ) (hβα : v.β ≤ v.α) (hw : ww ≤ 1)
    (hθ : 0 < k.θ) (hθ' : k.θ ≤ 1/2) (hsmall : 6*√v.g ≤ k.θ)
    (hτ : 0 < k.θ+u) (hτ' : k.θ+u < 1)
    (hB : f.B = B a ww)
    (hR : j.R = charge (x := y) (d := a) (w := ww) (j := r) (v := v) (k := k) u)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hrate : rate k.θ u k.γ K₁ K₂ ≤ k.fine)
    (hE : 0 ≤ E) (hpred : E ≤ K₁ * (1+d v.g) * (M v j i + f.B))
    (ht : 0 ≤ t) (ht' : t ≤ (1/C v.g v.s + 1/d v.g)/b)
    (hamp : v.a*A ≤ amplitude v f i j K₂ b t)
    (herr : i.err ≤ cost k v f j T (E+Z) A) :
    v.a*i.err ≤ 2*v.a*k.θ*f.B + k.fine*√(√v.g)*
      ((i.J+Comparison.residual v i j+i.R)+(j.J+Comparison.residual v i j+j.R)+v.g*f.B) := by
  have hl := low_physical (i := i) (f := f) y a ww r hv hβα hsmall hτ hτ' hR
  obtain ⟨hz,hz'⟩ := innovation_bound a ww (!r)
    (EuclideanSpace.basisFun (active a ww (!r)) ℝ) hv hθ hθ'
  rw [← hB] at hz'
  have hd := direct_bound hv hθ hsmall hK₁ hE hz hpred hz'
  have ha := hamp.trans (amplitude_bound hv hK₂ (le_bSq a hw) ht ht')
  have hr := rotation_bound (f := f) (j := j) (i := i) hv hθ'
  have hq := (budget_bounds (f := f) (i := i) (j := j) hv.hg).1
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrate (sqrt_nonneg (√v.g))) hq
  have hc := mul_le_mul_of_nonneg_left herr (weight_bounds v hv).2.1
  rw [cost] at hc
  rw [← residual_symm v i j]
  have he : budget v f i j =
      ((i.J+Comparison.residual v j i+i.R)+(j.J+Comparison.residual v j i+j.R)+v.g*f.B) := by
    unfold budget M
    rw [residual_symm v i j]
  rw [← he]
  unfold rate at h
  linarith only [hc,hl,hd,ha,hr,h]

end Six.OutputError
