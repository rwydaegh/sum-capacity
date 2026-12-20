import Six.OutputSecondDirect
import Six.MeanDegradeHeat

/-! # Undoing a diagonal whitening in conditional entropy

The reference change cancels all coordinate moments. The remaining
term is the sum of log variances and is constant along the path.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real OutputSecond MeanDegrade HeatBlocks FineRotation Finset
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω B ι : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace B]
    {n : ℕ} (e : OrthonormalBasis ι ℝ (Space n)) (T : ι → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → B} {Y : Ω → Space n}

local notation "A" => inverseRoot e T
local notation "J" => μ.map (fun z => (Y z,S z))
local notation "R" => μ.map S

omit [IsProbabilityMeasure μ] in
theorem whiten_price (ht : ∀ i, 0 < T i) (hy : Measurable Y) (hi : MemLp Y 2 μ) :
    MeanDegrade.price e (μ.map Y) T =
      (∑ i, log (T i)) + ∫ z, ‖A (Y z)‖^2 ∂μ := by
  have hh (i : ι) : Integrable (fun z => ⟪e i,Y z⟫^2) μ :=
    (hi.const_inner (𝕜 := ℝ) (e i)).integrable_sq
  have he (z) : ‖A (Y z)‖^2 = ∑ i, ⟪e i,Y z⟫^2 / T i := by
    rw [← e.sum_sq_inner_right]
    refine sum_congr rfl fun i _ => ?_
    rw [inverseRoot,diag_inner,mul_pow,inv_pow,sq_sqrt (ht i).le,div_eq_inv_mul]
  simp_rw [he]
  rw [MeanDegrade.price,sum_add_distrib,integral_finsetSum _ (fun i _ => (hh i).div_const _)]
  refine congrArg (_+·) (sum_congr rfl fun i _ => ?_)
  rw [MeanDegrade.moment,integral_map hy.aemeasurable (by fun_prop),integral_div]

theorem white_reference (ht : ∀ i, 0 < T i) (hs : Measurable S) (hy : Measurable Y) :
    klDiv J ((HeatBlocks.gaussian e T).prod R) = conditionalKL μ (A ∘ Y) S 1 := by
  let f : Space n ≃ᵐ Space n :=
    ⟨⟨A,rootMap e T,rootMap_inv e T ht,inv_rootMap e T ht⟩,
      (A).measurable,(rootMap e T).measurable⟩
  let g := f.prodCongr (MeasurableEquiv.refl B)
  have := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have := (Measure.isProbabilityMeasure_map_iff (hy.prodMk hs).aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have he : (HeatBlocks.gaussian e T).map f = normal n 1 := by
    rw [HeatBlocks.gaussian,Measure.map_map f.measurable (rootMap e T).measurable,
      show f ∘ rootMap e T = id from funext (inv_rootMap e T ht),Measure.map_id]
    simp [normal,show (fun z : Space n => z) = id from rfl]
  have hr : ((HeatBlocks.gaussian e T).prod R).map g = (normal n 1).prod R := by
    have hh := Measure.map_prod_map (HeatBlocks.gaussian e T) R f.measurable measurable_id
    rw [he,Measure.map_id] at hh
    exact hh.symm
  rw [Channel.kl_rearrange _ _ g,hr,Measure.map_map g.measurable (hy.prodMk hs)]
  rfl

variable [StandardBorelSpace B] [Nonempty B]

theorem undo_whitening (ht : ∀ i, 0 < T i) (hs : Measurable S) (hy : Measurable Y)
    (hi : MemLp Y 2 μ) (hf : conditionalKL μ (A ∘ Y) S 1 ≠ ∞) :
    conditionalKL μ Y S 1 ≠ ∞ ∧
    conditionalH μ Y S 1 = conditionalH μ (A ∘ Y) S 1 + ∑ i, log (T i) := by
  have := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have := (Measure.isProbabilityMeasure_map_iff (hy.prodMk hs).aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have hj : (J).fst = μ.map Y := Measure.fst_map_prodMk hy hs
  have hq (i : ι) : Integrable (fun z => ⟪e i,z⟫^2) (J).fst := by
    rw [hj,integrable_map_measure (by fun_prop) hy.aemeasurable]
    exact (hi.const_inner (𝕜 := ℝ) (e i)).integrable_sq
  have h := reference_joint e J R T (fun _ => 1) ht (fun _ => one_pos) hq
    ((white_reference e T μ ht hs hy).trans_ne hf)
  rw [white_reference e T μ ht hs hy,FineBlock.gaussian_const,hj,
    whiten_price e T μ ht hy hi,whiten_price e (fun _ => 1) μ (fun _ => one_pos) hy hi] at h
  have he (x : Space n) : inverseRoot e (fun _ => 1) x = x := by
    simp only [inverseRoot,sqrt_one,inv_one,diag_const,one_smul]
  simp only [he,log_one,sum_const_zero,zero_add] at h
  refine ⟨h.1,?_⟩
  simp only [conditionalH,conditionalKL,Function.comp_apply,div_one]
  simp only [conditionalKL,Function.comp_apply] at h
  linarith only [h.2]

end Six.OutputError
