import Six.MeanWindowLowMoment
import Six.MeanWindowHighAxes
import Six.MeanWindowHighGauss

/-! Marginal estimates for the weak heat, the two pilot increments
and either Gaussian partner. -/

noncomputable section
namespace Six.MeanWindowLow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace

open GaussianInputs FrameLabel MeanWindowHigh DirectSim TerminalRows
  PilotCharge Comparison HeatBlocks FineRotation
open scoped Classical

variable {m : ℕ} {t g : ℝ}

theorem isotropic (u : Space m) (ht : 0 ≤ t) (hgt : g*t ≤ 1/1000) :
    Moment (normal m t) g (fun z => ⟪u,z⟫) (1/1000 * ‖u‖^2) := by
  refine ⟨((DirectSim.normal_center m t).1.const_inner (𝕜 := ℝ) u).integrable_sq,?_⟩
  rw [normal_moment u ht,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hgt (sq_nonneg _)

theorem diagonal (B : Fin m → ℝ) (u : Space m) (hg : 0 ≤ g)
    (hB : ∀ i, 0 ≤ B i ∧ B i ≤ t) (hgt : g*t ≤ 1/1000) :
    Moment (gaussian (DirectSim.basis m) B) g (fun z => ⟪u,z⟫) (1/1000 * ‖u‖^2) := by
  refine ⟨((diagonal_center B).1.const_inner (𝕜 := ℝ) u).integrable_sq,?_⟩
  let e := DirectSim.basis m
  have he : ‖rootMap e B u‖^2 ≤ t * ‖u‖^2 := by
    rw [← e.sum_sq_inner_right,← e.sum_sq_inner_right u,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [rootMap,diag_inner,mul_pow,sq_sqrt (hB i).1]
    exact mul_le_mul_of_nonneg_right (hB i).2 (sq_nonneg _)
  rw [gaussian,integral_map (by fun_prop) (by fun_prop)]
  simp only [rootMap,← diag_symm,std_moment]
  refine (mul_le_mul_of_nonneg_left he hg).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hgt (sq_nonneg _)

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {δ : ℝ}

local notation "S" => weak d w j
local notation "L" => lowSet x d w j v
local notation "e" => FrameLabel.direct d w (!j)
local notation "f" => terminalAxes x (design d w j x v)
local notation "l" => Fintype.card S
local notation "p" => Fintype.card L

theorem weak_noise (hv : Valid v δ) (hg : v.g * (v.t + WeakNoise.variance k v b) ≤ 1/1000)
    (u : Space l) :
    Moment (gaussian (DirectSim.basis l) (weakHeat d w j v k b)) v.g (fun z => ⟪u,z⟫)
      (1/1000 * ‖u‖^2) := by
  refine diagonal _ _ hv.hg.le (fun i => ⟨?_,?_⟩) hg
  · exact le_trans (by linarith only [b.H_pos,b.D_ge]) (weak_margin v k b d w j hv i)
  · have hs : 0 ≤ v.s := by linarith only [hv.hδ,(abs_lt.mp hv.near.s_close).1,exp_one_gt_two]
    exact le_trans (sub_le_self _ (mul_nonneg hs (sq_nonneg _)))
      (le_add_of_nonneg_left hv.near.t_lo)

theorem pilot_noise (hv : Valid v δ) (hg : v.g * (1+v.p) ≤ 1/1000) (u : Space p) :
    Moment (stdGaussian (Space n)) v.g (fun z => √k.θ * ⟪u,lowSignal d w j x v z⟫)
      (1/1000 * ‖u‖^2) := by
  have hi := ((standard_center n).1.const_inner (𝕜 := ℝ) (extend f L u)).integrable_sq
  unfold lowSignal
  simp_rw [← extend_inner]
  constructor
  · simp only [mul_pow]
    exact hi.const_mul _
  · simp only [mul_pow,sq_sqrt k.θ_nonneg,integral_const_mul,std_moment,extend_norm]
    rw [← mul_assoc]
    have he : k.θ ≤ 1+v.p := k.θ_le.trans (le_add_of_nonneg_right hv.hp.le)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he hv.hg.le).trans hg)
      (sq_nonneg _)

end Six.MeanWindowLow
