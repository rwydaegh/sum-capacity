import Six.SyncProjectBase

/-! The two noise coefficients form a row of an orthogonal matrix
at every coordinate. Regression on the first row retains precisely
the corresponding multiple of that row. -/

noncomputable section
namespace Six.SyncProject

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  SyncJoin FineRotation Real
open scoped RealInnerProductSpace

variable {n : ℕ} {ι : Type} (U : ι → Space n) (K : Fin n → ℝ) (β : ℝ)
    (hk : ∀ i, 0 < K i) (hb : 0 ≤ β)

local notation "γ" => stdGaussian (Space n)
local notation "γ₂" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))

include hk hb

theorem T_pos (i : Fin n) : 0 < T K β i :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg hb (hk i).le)

theorem a_eq (i : Fin n) : a K β i = √(K i) / √(K i+β) := by
  have he : T K β i = (K i+β)/K i := by
    rw [T,add_div,div_self (hk i).ne']
  rw [a,he,Real.sqrt_div (add_pos_of_pos_of_nonneg (hk i) hb).le,inv_div]

theorem unit (i : Fin n) : (a K β i)^2 + (b K β i)^2 = 1 := by
  have hp := add_pos_of_pos_of_nonneg (hk i) hb
  rw [a_eq K β hk hb,b,div_pow,sq_sqrt (hk i).le,sq_sqrt hp.le,
    sq_sqrt (div_nonneg hb hp.le),← add_div,div_self hp.ne']

theorem noise_law : MeasurePreserving (noise K β) γ₂ γ :=
  ⟨by unfold noise FineRotation.mix; fun_prop,(mix_law (axes n) (unit K β hk hb)).map_eq⟩

theorem sample_actual (j : ι) (z : Space n × Space n) (i : Fin n) :
    actual K β i (sample U K β j z) =
      √(K i) * (U j i + z.1 i) + √β * z.2 i := by
  have hp := sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hk i) hb)
  rw [actual,sample_apply,a_eq K β hk hb,b,Real.sqrt_div hb,mul_add,← mul_assoc,
    mul_div_cancel₀ _ hp.ne',← mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem sample_integral (j : ι) (g : Space n → ℝ)
    (hg : AEStronglyMeasurable (fun z => g (star U K β j + z)) γ) :
    (∫ z, g (sample U K β j z) ∂γ₂) = ∫ z, g (star U K β j + z) ∂γ :=
  (noise_law K β hk hb).hasLaw.integral_comp hg

theorem sample_lp (j : ι) {g : Space n → ℝ}
    (hg : MemLp (fun z => g (star U K β j + z)) 2 γ) :
    MemLp (fun z => g (sample U K β j z)) 2 γ₂ :=
  hg.comp_measurePreserving (noise_law K β hk hb)

theorem rotate_integral (i : Fin n) {g : Space n → ℝ} (hg : MemLp g 2 γ) :
    (∫ z : Space n × Space n, z.1 i * g (noise K β z) ∂γ₂) =
      ∫ z, a K β i * z i * g z ∂γ := by
  let e := axes n
  have hi : MemLp (fun z => g z • e i) 2 γ :=
    hg.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
  have hr := rotate_pair e i (unit K β hk hb) hi 1 0
  simp only [one_smul,mul_one,sub_zero,proj_eq,real_inner_smul_left,real_inner_smul_right,
    e.inner_eq_one] at hr
  simpa only [e,axes,EuclideanSpace.basisFun_inner,noise,mul_comm] using hr

end Six.SyncProject
