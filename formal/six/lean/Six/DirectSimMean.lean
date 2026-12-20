import Six.DirectSimOriginalLow

/-! Zero means and finite second moments, including for conditional
averages and linear projections. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters Letters.Channel GaussianInputs HeatBlocks

variable {Ω Ξ E F : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} {ν : Measure Ξ} {X Y : Ω → E} {W : Ω → F}

def Center (μ : Measure Ω) (X : Ω → E) := MemLp X 2 μ ∧ (∫ ω, X ω ∂μ) = 0

namespace Center

omit [CompleteSpace E] in
theorem pull {g : Ξ → Ω} (h : Center μ X) (hp : MeasurePreserving g ν μ) :
    Center ν (fun z => X (g z)) :=
  ⟨h.1.comp_measurePreserving hp,(hp.hasLaw.integral_comp h.1.aestronglyMeasurable).trans h.2⟩

omit [CompleteSpace E] in
theorem add [IsProbabilityMeasure μ] (h : Center μ X) (k : Center μ Y) :
    Center μ (fun ω => X ω + Y ω) := by
  refine ⟨h.1.add k.1,?_⟩
  rw [integral_add (h.1.integrable (by norm_num)) (k.1.integrable (by norm_num)), h.2,k.2,zero_add]

omit [CompleteSpace E] in
theorem scale (h : Center μ X) (r : ℝ) : Center μ (fun ω => r • X ω) := by
  refine ⟨h.1.const_smul r,?_⟩
  rw [integral_smul,h.2,smul_zero]

theorem linear [IsProbabilityMeasure μ] (h : Center μ X) (f : E →L[ℝ] F) :
    Center μ (fun ω => f (X ω)) := by
  refine ⟨h.1.continuousLinearMap_comp f,?_⟩
  rw [f.integral_comp_comm (h.1.integrable (by norm_num)),h.2,map_zero]

theorem pair [IsProbabilityMeasure μ] (h : Center μ X) (k : Center μ W) :
    Center μ (fun ω => (X ω,W ω)) := by
  have hh := (h.linear (ContinuousLinearMap.inl ℝ E F)).add
    (k.linear (ContinuousLinearMap.inr ℝ E F))
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using hh

theorem conditional [IsProbabilityMeasure μ] (h : Center μ X)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    Center (mΩ := mΩ) μ (μ[X | m]) :=
  ⟨h.1.condExp (by norm_num),(integral_condExp hm).trans h.2⟩

end Center

variable {n : ℕ}

theorem word_center (x : Word n) : Center x.p.dist x.X := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => ‖x.X i‖)).bddAbove
  exact ⟨MemLp.of_bound (measurable_of_finite x.X).aestronglyMeasurable C
    (ae_of_all _ fun i => hC (Set.mem_range_self i)),(Entropy.Law.integral_dist x.p x.X).trans x.centered⟩

theorem standard_center (n : ℕ) : Center (stdGaussian (Space n)) id :=
  ⟨IsGaussian.memLp_two_id,integral_id_stdGaussian⟩

theorem diagonal_center (B : Fin n → ℝ) : Center (gaussian (basis n) B) id := by
  have hi : MemLp id 2 (gaussian (basis n) B) := by
    unfold gaussian
    exact IsGaussian.memLp_two_id
  refine ⟨hi,?_⟩
  rw [gaussian,integral_map (rootMap (basis n) B).continuous.aemeasurable
    measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  rw [(rootMap (basis n) B).integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_stdGaussian,map_zero]

theorem normal_center (n : ℕ) (u : ℝ) : Center (normal n u) id := by
  rw [← FineBlock.gaussian_const (basis n) u]
  exact diagonal_center _

end Six.DirectSim
