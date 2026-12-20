import Six.OutputErrorObserve

/-! # Forgetting part of a conditioning observation

A relative score subtracts a field already observable from the
coarser reading. Its energy decreases when the conditioning is
reduced. Both tests are evaluated on a single probability space.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y S H Z : Ω → E}

theorem regression_energy (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (h : (∫ z, ⟪X z,Y z⟫ ∂μ) = ∫ z, ‖Y z‖^2 ∂μ) :
    (∫ z, ‖Y z‖^2 ∂μ) ≤ ∫ z, ‖X z‖^2 ∂μ := by
  have hn : 0 ≤ ∫ z, ‖X z-Y z‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hc := (Heat.pair_int hx hy).const_mul 2
  simp only [norm_sub_sq_real] at hn
  rw [integral_add (hx.norm.integrable_sq.sub' hc) hy.norm.integrable_sq,
    integral_sub hx.norm.integrable_sq hc,integral_const_mul,h] at hn
  linarith only [hn]

variable [MeasurableSpace E] [MeasurableSpace B] {V : Ω → B}

theorem relative_tests (h : Tests μ V X Z) (h' : Tests μ V Y Z)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hs : MemLp S 2 μ)
    (r : ℝ) {G : B → E} (hg : Measurable G) (he : ∀ z, r • Y z - S z = G (V z)) :
    (∫ z, ‖r • Y z - S z‖^2 ∂μ) ≤ ∫ z, ‖r • X z - S z‖^2 ∂μ := by
  have h₁ : MemLp (fun z => r • X z - S z) 2 μ := (hx.const_smul r).sub hs
  have h₂ : MemLp (fun z => r • Y z - S z) 2 μ := (hy.const_smul r).sub hs
  have h₃ : (fun z => r • Y z - S z) = G ∘ V := funext he
  have h₄ : MemLp (G ∘ V) 2 μ := h₃ ▸ h₂
  have hh := (h G hg h₄).trans (h' G hg h₄).symm
  have hu : (∫ z, ⟪r • X z - S z,(G ∘ V) z⟫ ∂μ) =
      ∫ z, ⟪r • Y z - S z,(G ∘ V) z⟫ ∂μ := by
    simp only [inner_sub_left,real_inner_smul_left]
    rw [integral_sub ((Heat.pair_int hx h₄).const_mul r) (Heat.pair_int hs h₄),
      integral_sub ((Heat.pair_int hy h₄).const_mul r) (Heat.pair_int hs h₄),
      integral_const_mul,integral_const_mul,hh]
  rw [← h₃] at hu
  simp only [real_inner_self_eq_norm_sq] at hu
  exact regression_energy h₁ h₂ hu

end Six.OutputError
