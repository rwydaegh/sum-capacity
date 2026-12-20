import Six.OutputSecondSeparate

/-! Exact mean square displacement of the innovation. The component
orthogonal to it is independent and contributes no cross moment. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Real WithLp
  FineRotation Finset
open scoped ENNReal RealInnerProductSpace

variable {m : ℕ} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (Space m)) (c : ι → ℝ)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G Z : Ω → Space m}

private theorem energy_diag :
    (∫ z, ⟪z,diag e c z⟫ ∂stdGaussian (Space m)) = ∑ i, c i := by
  have he (z) : ⟪z,diag e c z⟫ = ∑ i, c i * ⟪e i,z⟫^2 := by
    rw [← e.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [diag_inner,real_inner_comm z]; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (HeatBlocks.noise_lp e i).integrable_sq.const_mul _)]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,HeatBlocks.noise_second e i,mul_one]

omit [IsProbabilityMeasure μ] in
private theorem inner_mem (hx : MemLp G 2 μ) (hy : MemLp Z 2 μ) :
    Integrable (fun z => ⟪G z,Z z⟫) μ :=
  (hx.norm.integrable_mul hy.norm).mono' (hx.aestronglyMeasurable.inner hy.aestronglyMeasurable)
    (ae_of_all _ fun z => norm_inner_le_norm (G z) (Z z))

private theorem centered_inner (hg : MeasurePreserving G μ (stdGaussian (Space m)))
    (hz : MemLp Z 2 μ) (hi : IndepFun G (fun z => Z z - diag e c (G z)) μ) :
    (∫ z, ⟪G z,Z z⟫ ∂μ) = ∑ i, c i := by
  have hg' : MemLp G 2 μ := IsGaussian.memLp_two_id.comp_measurePreserving hg
  have hr := hg'.continuousLinearMap_comp (diag e c)
  have he := hi.integral_bilin (hg'.integrable (by norm_num))
    ((hz.sub hr).integrable (by norm_num)) (innerSL ℝ)
  have hm : (∫ z, G z ∂μ) = 0 := by
    simpa only [Function.comp_apply,id_eq,integral_id_stdGaussian] using hg.hasLaw.integral_comp
      (f := id) (by fun_prop)
  have hx : (∫ z, ⟪G z,Z z - diag e c (G z)⟫ ∂μ) = 0 := by
    simpa only [hm,map_zero,zero_apply] using! he
  have ha : (∫ z, ⟪G z,diag e c (G z)⟫ ∂μ) = ∑ i, c i :=
    (hg.hasLaw.integral_comp (f := fun z => ⟪z,diag e c z⟫) (by fun_prop)).trans (energy_diag e c)
  simp_rw [inner_sub_right] at hx
  rw [integral_sub (inner_mem hg' hz) (inner_mem hg' hr),ha] at hx
  exact sub_eq_zero.mp hx

theorem residual_energy (hg : MeasurePreserving G μ (stdGaussian (Space m)))
    (hz : MeasurePreserving Z μ (stdGaussian (Space m)))
    (hi : IndepFun G (fun z => Z z - diag e c (G z)) μ) :
    (∫ z, ‖Z z - G z‖^2 ∂μ) = ∑ i, 2 * (1 - c i) := by
  have hg' : MemLp G 2 μ := IsGaussian.memLp_two_id.comp_measurePreserving hg
  have hz' : MemLp Z 2 μ := IsGaussian.memLp_two_id.comp_measurePreserving hz
  have hm {X : Ω → Space m} (h : MeasurePreserving X μ (stdGaussian (Space m))) :
      (∫ z, ‖X z‖^2 ∂μ) = m := by
    have hu := h.hasLaw.integral_comp (f := fun z => ‖z‖^2) (by fun_prop)
    rw [MarkFisher.second] at hu
    simpa only [Space,finrank_euclideanSpace_fin,Function.comp_apply] using hu
  have hc : (Fintype.card ι : ℝ) = m := by
    have he := Module.finrank_eq_card_basis e.toBasis
    simp only [Space,finrank_euclideanSpace_fin] at he
    exact_mod_cast he.symm
  have hh := (inner_mem hg' hz').const_mul 2
  simp_rw [norm_sub_rev (Z _),norm_sub_sq_real]
  erw [integral_add (hg'.norm.integrable_sq.sub hh) hz'.norm.integrable_sq,
    integral_sub hg'.norm.integrable_sq hh,integral_const_mul,hm hg,hm hz,
    centered_inner e c hg hz' hi,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hc]
  ring

end Six.OutputSecond
