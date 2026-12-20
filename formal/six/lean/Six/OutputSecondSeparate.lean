import Six.OutputSecondDual
import Six.OutputSecondMetric

/-! The standardized residual in the second block is independent of
the remaining Gaussian coordinates. Its coefficient is the same on
both signs of the original channel. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real WithLp
  FineRotation
open scoped ENNReal RealInnerProductSpace

variable {b h r m : ℕ} {ι : Type} [Fintype ι]
    (J : Space r × Space m ≃ᵐ Space b × Space h)
    (e : OrthonormalBasis ι ℝ (Space m)) (s : ι → ℝ) {θ d : ℝ}

def coefficient (θ d : ℝ) (i : ι) := 1 / √(1 + Innovation.q θ d (s i))

local notation "c" => coefficient s θ d
local notation "α" => √(OutputError.v₀ θ d)
local notation "V" => Space r × Space m
local notation "D" => Space b × Space h
local notation "L" => diag e c
local notation "P" => dualTest J e c α
local notation "G" => separate J e c α
local notation "R" => leftover J e c α
local notation "γ" => Measure.prod (stdGaussian (Space b)) (stdGaussian (Space h))

theorem alpha_pos (ht : θ < 1) (hd : 0 < d) : 0 < α :=
  sqrt_pos.mpr (inv_pos.mpr (add_pos (one_div_pos.mpr (sub_pos.mpr ht))
    (one_div_pos.mpr hd)))

private theorem normalize_dual (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d)
    (u : Space m) :
    (α⁻¹)^2 * ‖diag e s (L u)‖^2 + (‖L u‖^2 - ‖diag e s (L u)‖^2) = ‖u‖^2 := by
  have hh : (α⁻¹)^2 - 1 = Innovation.precision θ d := by
    have hh := Real.sq_sqrt (show 0 ≤ OutputError.v₀ θ d from
      (inv_pos.mpr (add_pos (one_div_pos.mpr (sub_pos.mpr ht')) (one_div_pos.mpr hd))).le)
    rw [inv_pow,hh,OutputError.v₀,inv_inv,Innovation.precision]
    have h₀ := sub_pos.mpr ht'
    field_simp
    ring
  rw [show ∀ x y z : ℝ, x*y+(z-y) = z+(x-1)*y from fun x y z => by ring,hh]
  simp only [← e.sum_sq_inner_right,diag_inner,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₀ : 0 < Innovation.precision θ d := add_pos
    (div_pos ht (sub_pos.mpr ht')) (one_div_pos.mpr hd)
  have hq : 0 < 1 + Innovation.q θ d (s i) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) h₀.le)
  simp only [coefficient,mul_pow,div_pow,sq_sqrt hq.le,one_pow]
  field_simp
  unfold Innovation.q
  ring

theorem dual_norm (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d)
    (hn : ∀ p, ‖(J p).1‖^2 + ‖(J p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2)
    (hs : ∀ z, ‖(J (0,z)).1‖^2 = ‖diag e s z‖^2)
    (u : Space m) :
    ‖((P) u).1‖^2 + ‖((P) u).2‖^2 = ‖u‖^2 := by
  have h := hn (0,L u)
  simp only [hs,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  simp only [dualTest,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hs]
  rw [show ‖(J (0,L u)).2‖^2 = ‖L u‖^2 - ‖diag e s (L u)‖^2 by linarith only [h]]
  exact normalize_dual e s ht ht' hd u

theorem separate_meas (c₀ : ι → ℝ) (a : ℝ) :
    Measurable (separate J e c₀ a) :=
  (diag e c₀).measurable.comp
    (J.symm.measurable.comp ((measurable_fst.const_smul a⁻¹).prodMk measurable_snd)).snd

theorem leftover_meas (c₀ : ι → ℝ) (a : ℝ) :
    Measurable (leftover J e c₀ a) :=
  (MeasurableEquiv.toLp 2 V).measurable.comp
    ((J.symm.measurable.comp ((measurable_fst.const_smul a).prodMk measurable_snd)).sub
      (measurable_const.prodMk ((diag e c₀).measurable.comp (separate_meas J e c₀ a))))

theorem separate_law (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d)
    (hadd : ∀ p q, J (p+q) = J p + J q)
    (hn : ∀ p, ‖(J p).1‖^2 + ‖(J p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2)
    (hs : ∀ z, ‖(J (0,z)).1‖^2 = ‖diag e s z‖^2) :
    MeasurePreserving (fun z => ((G) z,(R) z)) γ
      ((stdGaussian (Space m)).prod ((γ).map R)) := by
  have hp := dual_norm J e s ht ht' hd hn hs
  exact split_gaussian P (resTest J e c α) (separate_meas J e c α) (leftover_meas J e c α)
    (dual_inner J e c α hadd hn) (leftover_inner J e c α hadd hn) hp
    (dual_orthogonal J e c α (alpha_pos ht' hd).ne' hadd hn hp)

end Six.OutputSecond
