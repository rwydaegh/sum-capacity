import Six.SyncJoinClocks

/-! Separate residuals as Gaussian L² functions. The direct error
in the high block is exactly its normalized MMSE. Centering the
opposite residual in its input letter gives the variance in the
covariance estimates. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Real HeatBlocks FineDiagonal SyncGradient Finset Filter
open scoped RealInnerProductSpace

abbrev Noise (n : ℕ) := Lp ℝ 2 (stdGaussian (Space n))

variable {n : ℕ} (X : Word n) (S : Fin n → ℝ) (i : Fin n)

local notation "γ" => stdGaussian (Space n)
local notation "v" => centers (axes n) X.X S

theorem noise_norm (g : Noise n) {f : Space n → ℝ} (h : ⇑g =ᵐ[γ] f) :
    ‖g‖^2 = ∫ z, (f z)^2 ∂γ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz,Real.inner_apply,sq]

def secondError (a : X.I) : Noise n := (R_lp (axes n) X.p X.X S i a).toLp _

theorem second_ae (a : X.I) :
    ⇑(secondError X S i a) =ᵐ[γ] R (axes n) X.p X.X S i a :=
  (R_lp (axes n) X.p X.X S i a).coeFn_toLp

theorem second_energy :
    (∑ a, X.p.prob a * ‖secondError X S i a‖^2) = e_sq (axes n) X.p X.X S i := by
  exact sum_congr rfl fun a _ => congrArg (X.p.prob a * ·)
    (noise_norm _ (second_ae X S i a))

theorem second_center :
    (∑ a, X.p.prob a * ‖secondError X S i a - ∑ b, X.p.prob b • secondError X S i b‖^2) =
      η (axes n) X.p X.X S i := by
  have he (b : X.I) : ⇑(X.p.prob b • secondError X S i b) =ᵐ[γ]
      (fun z => X.p.prob b * R (axes n) X.p X.X S i b z) := by
    filter_upwards [Lp.coeFn_smul (X.p.prob b) (secondError X S i b),
      second_ae X S i b] with z hz hu
    rw [hz,Pi.smul_apply,hu,smul_eq_mul]
  have hm := (Lp.coeFn_finsetSum univ (fun b => X.p.prob b • secondError X S i b)).trans
    (eventuallyEq_sum fun b _ => he b)
  unfold η
  refine sum_congr rfl fun a _ => congrArg (X.p.prob a * ·) (noise_norm _ ?_)
  filter_upwards [Lp.coeFn_sub (secondError X S i a) (∑ b, X.p.prob b • secondError X S i b),
    second_ae X S i a,hm] with z hz hu hw
  rw [hz,Pi.sub_apply,hu,hw,Finset.sum_apply]

def errorAxis (a : X.I) : Noise n := (axis_lp (axes n) X.p v i a).toLp _

def errorNoise : Noise n := (noise_lp (axes n) i).toLp _

def errorObs (a : X.I) : Noise n :=
  (((memLp_const (v a)).add (IsGaussian.memLp_two_id (μ := γ))).continuousLinearMap_comp
    (innerSL ℝ (axes n i))).toLp _

def firstError (h : ℝ) (a : X.I) : Noise n :=
  errorAxis X S i a - errorNoise i + h • (errorAxis X S i a - errorObs X S i a)

theorem first_norm_zero (a : X.I) :
    ‖firstError X S i 0 a‖^2 =
      (∫ z, axis (axes n) X.p v i a z ^ 2 ∂γ) -
      2 * (∫ z, axis (axes n) X.p v i a z * ⟪axes n i,z⟫ ∂γ) + 1 := by
  let f := axis (axes n) X.p v i a
  let g := fun z : Space n => ⟪axes n i,z⟫
  have hf := axis_lp (axes n) X.p v i a
  have hg := noise_lp (axes n) i
  have hfg : Integrable (fun z => f z * g z) γ := hf.integrable_mul hg
  rw [firstError,zero_smul,add_zero]
  have hu : ⇑(errorAxis X S i a - errorNoise i) =ᵐ[γ] fun z => f z - g z := by
    filter_upwards [Lp.coeFn_sub (errorAxis X S i a) (errorNoise i), hf.coeFn_toLp,
      hg.coeFn_toLp] with z hz hx hy
    exact hz.trans (congrArg₂ (· - ·) hx hy)
  rw [noise_norm _ hu, ← noise_second (axes n) i, ← integral_const_mul,
    ← integral_sub hf.integrable_sq (hfg.const_mul 2),
    ← integral_add (hf.integrable_sq.sub' (hfg.const_mul 2)) hg.integrable_sq]
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [f,g]; ring)

theorem first_energy (hs : 0 < S i) :
    (∑ a, X.p.prob a * ‖firstError X S i 0 a‖^2) = MMSE.M (axes n) X.p X.X S i / S i := by
  simp only [first_norm_zero, mul_add, mul_sub, mul_one, mul_left_comm (X.p.prob _) (2:ℝ),
    sum_add_distrib, sum_sub_distrib, ← mul_sum, noise_axis, X.p.total]
  rw [M_eq (axes n) X.p X.X S i hs, F_eq (axes n) X.p X.X S i hs]
  field_simp
  ring

end Six.SyncJoin
