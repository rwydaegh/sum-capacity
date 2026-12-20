import Six.FrameClean

/-! # The pilot noise that enters the weak observation

In a paired plane only the projection on the other low axis enters.
Each such component has variance θ times the squared sine. On every
unpaired line the contribution is zero.
-/

noncomputable section
namespace Six.HighTilt

open Letters.Channel MeasureTheory ProbabilityTheory Finset Frames AngleGeometry
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (θ : ℝ)

local notation "I" => active d w (!j)
local notation "γ" => stdGaussian (Space n)

def noise (z : Space n) : V I :=
  WithLp.toLp 2 (fun i : I => s i.val.val * Real.sqrt θ * ⟪lo i.val.val (!j),z⟫)

theorem measurable_noise : Measurable (noise d w j θ) := by
  unfold noise
  fun_prop

theorem sum_sine : (∑ i : I, (s i.val.val)^2) = B d w := by
  rw [B_eq d w (!j)]
  refine (Finset.sum_subset (subset_univ (pairs d w (!j))) ?_).symm
  intro i _ hi
  have ha := (mem_filter.mp i.property).2
  have hn : ¬paired w i.val.val = true := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  generalize i.val.val = b at ha hn ⊢
  cases b <;> simp_all [s,lineType]

private theorem coordinate (v : Space n) :
    Integrable (fun x => ⟪v,x⟫^2) γ ∧ (∫ x, ⟪v,x⟫^2 ∂γ) = ‖v‖^2 := by
  have hm : MemLp (fun x : Space n => ⟪v,x⟫) 2 γ :=
    IsGaussian.memLp_two_id.const_inner v
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  refine ⟨by simpa only [Real.norm_eq_abs,sq_abs] using hi,?_⟩
  have h := congrArg (fun F : Space n →L[ℝ] Space n →L[ℝ] ℝ => F v v)
    (covarianceBilin_stdGaussian (E := Space n))
  change covarianceBilin γ v v = innerSL ℝ v v at h
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] at h
  simpa only [id_eq,integral_id_stdGaussian,sub_zero,sq] using h

theorem energy (hθ : 0 ≤ θ) :
    Integrable (fun z => ‖noise d w j θ z‖^2) γ ∧
    (∫ z, ‖noise d w j θ z‖^2 ∂γ) = θ*B d w := by
  have hn (i : I) : ‖lo i.val.val (!j)‖ = 1 :=
    (i.val.val.frame_orthonormal (!j)).1 _
  have he (z : Space n) : ‖noise d w j θ z‖^2 =
      ∑ i : I, (s i.val.val^2 * θ) * ⟪lo i.val.val (!j),z⟫^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq,noise,mul_pow,Real.sq_sqrt hθ]
  have hi (i : I) (_ : i ∈ univ) := (coordinate (lo i.val.val (!j))).1.const_mul (s i.val.val^2 * θ)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,← sum_sine d w j,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,(coordinate _).2,hn,one_pow,mul_one,mul_comm]

def mix (z : Space n) (r : V I) : V I :=
  WithLp.toLp 2 (fun i : I => noise d w j θ z i + c i.val.val * r i)

theorem measurable_mix : Measurable (fun z : Space n × V I => mix d w j θ z.1 z.2) := by
  have := measurable_noise d w j θ
  unfold mix
  fun_prop

theorem pointwise (z : Space n) (r : V I) :
    ‖mix d w j θ z r‖^2 ≤ 2*‖noise d w j θ z‖^2 + 2*‖r‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (s_c i.val.val).2.2
  have hc : (c i.val.val)^2 ≤ 1 := by linarith only [h,sq_nonneg (s i.val.val)]
  change (noise d w j θ z i + c i.val.val * r i)^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (r i)),
    sq_nonneg (noise d w j θ z i - c i.val.val * r i)]

theorem cost {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Space n} {R : Ω → V I} (hz : MeasurePreserving Z μ γ)
    (hr : Measurable R) (hθ : 0 ≤ θ)
    (hi : Integrable (fun ω => ‖R ω‖^2) μ) :
    Integrable (fun ω => ‖mix d w j θ (Z ω) (R ω)‖^2) μ ∧
    (∫ ω, ‖mix d w j θ (Z ω) (R ω)‖^2 ∂μ) ≤
      2*θ*B d w + 2*(∫ ω, ‖R ω‖^2 ∂μ) := by
  obtain ⟨ha,hb⟩ := energy d w j θ hθ
  have he : Integrable (fun ω => ‖noise d w j θ (Z ω)‖^2) μ :=
    hz.integrable_comp_of_integrable ha
  have hh := (he.const_mul 2).add (hi.const_mul 2)
  have hm := (measurable_mix d w j θ).comp (hz.measurable.prodMk hr)
  have hx : Integrable (fun ω => ‖mix d w j θ (Z ω) (R ω)‖^2) μ := by
    refine hh.mono' (hm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pointwise d w j θ _ _
  refine ⟨hx,(integral_mono hx hh (fun ω => pointwise d w j θ _ _)).trans_eq ?_⟩
  have hu : (∫ ω, ‖noise d w j θ (Z ω)‖^2 ∂μ) = θ*B d w :=
    (hz.hasLaw.integral_comp ha.aestronglyMeasurable).trans hb
  simp only [Pi.add_apply]
  rw [integral_add (he.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,hu,mul_assoc 2 θ]

end Six.HighTilt
