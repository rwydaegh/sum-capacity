import Six.MeanDegradeDrawn

/-! Each receiver can choose the sign of its interference coefficient
independently. Reflecting the entire second input preserves the two
Gaussian reference laws and the displacement and covariance costs. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel SyncJoin HeatBlocks
open scoped ENNReal Classical

variable {Ω : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def signed (c : ℝ) (X : Ω → E) (ω : Ω) := c • X ω

variable (c : ℝ) (hc : c^2 = 1)

include hc in
theorem sign_twice (x : E) : c • c • x = x := by rw [smul_smul,← sq,hc,one_smul]

include hc in
theorem sign_norm (x : E) : ‖c • x‖ = ‖x‖ := by
  have hh : |c| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hc,one_pow])
  rw [norm_smul,Real.norm_eq_abs,hh,one_mul]

def flip (n : ℕ) (hc : c^2 = 1) : Space n ≃ₗᵢ[ℝ] Space n where
  toFun x := c • x
  invFun x := c • x
  left_inv := sign_twice c hc
  right_inv := sign_twice c hc
  map_add' := smul_add c
  map_smul' := by intro r x; exact smul_comm c r x
  norm_map' := sign_norm c hc

include hc in
theorem flip_gaussian {n : ℕ} (S : Fin n → ℝ) :
    MeasurePreserving (fun z => c • z) (gaussian (axes n) S) (gaussian (axes n) S) := by
  have hg : MeasurePreserving (fun z => c • z) (stdGaussian (Space n)) (stdGaussian (Space n)) :=
    ⟨measurable_id.const_smul c,stdGaussian_map (flip c n hc)⟩
  have hr := (rootMap (axes n) S).continuous.measurable
  refine ⟨measurable_id.const_smul c,?_⟩
  rw [gaussian,Measure.map_map hg.measurable hr]
  have he : (fun z => c • z) ∘ rootMap (axes n) S =
      rootMap (axes n) S ∘ (fun z => c • z) := funext fun _ => (map_smul _ _ _).symm
  rw [he,← Measure.map_map hr hg.measurable,hg.map_eq]

include hc in
theorem flip_normal (n : ℕ) (t : ℝ) :
    MeasurePreserving (fun z => c • z) (normal n t) (normal n t) := by
  simpa only [FineBlock.gaussian_const] using flip_gaussian c hc (fun _ : Fin n => t)

section Product
variable {α β : Type} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure β} [IsProbabilityMeasure ρ]
    {X : Ω → α} {Y : Ω → β} {F : α → α} {G : β → β}

theorem image_product (h : MeasurePreserving (fun z => (X z,Y z)) μ ((μ.map X).prod ρ))
    (hf : Measurable F) (hg : MeasurePreserving G ρ ρ) :
    MeasurePreserving (fun z => (F (X z),G (Y z))) μ ((μ.map (F ∘ X)).prod ρ) := by
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff h.measurable.fst.aemeasurable).mpr inferInstance
  rw [← Measure.map_map hf h.measurable.fst]
  exact ((hf.measurePreserving _).prod hg).comp h

end Product

variable [MeasurableSpace Ω] {μ : Measure Ω}
    {n m : ℕ} (s : Setup n m) (Z : Ω → Space (n+m))

include hc in
theorem signed_power : s.power μ (signed c Z) = s.power μ Z := by
  simp only [Setup.power,signed,map_smul,sign_norm c hc]

include hc in
theorem signed_cov : s.cov μ (signed c Z) = s.cov μ Z := by
  have he (x y : ℝ) : c*x*(c*y) = x*y := by
    rw [mul_mul_mul_comm,← sq,hc,one_mul]
  simp only [Setup.cov,signed,map_smul,PiLp.smul_apply,smul_eq_mul,he]

end Six.MeanDegrade
