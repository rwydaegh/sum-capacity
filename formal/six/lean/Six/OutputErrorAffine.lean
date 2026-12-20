import Six.OutputErrorConditional
import Six.OutputErrorCoordinates

/-! # The amplitude path of a Gaussian mixture with side information

Conditionally on the side observation, the latent displacement and
the input may be dependent. Whitening uses the same positive diagonal
operator for the displacement and for the score in the dual pairing.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B Ξ ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Ξ]
    (e : OrthonormalBasis ι ℝ E) (a : ι → ℝ)
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    {X R : Ω → E} {μ : Measure Ξ} {T : Ξ → B × Ω × E}

local notation "P" => experiment ν K E
local notation "S" => (mixed K X ∘ view X)

theorem conditional_tangent (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν))
    (hR : Measurable R) (hj : MemLp R 2 (K ∘ₘ ν)) (hT : MeasurePreserving T μ P)
    (v : ℝ) :
    2*Smoothed.conditional ν K (fun z => X z + v • diag e a (R z)) -
      2*Smoothed.conditional ν K X ≤
      v*(2*⟪scale a (coord e ((mixed_lp ν K X hX).comp_measurePreserving hT)),
        coord e ((latent_lp ν K hj).comp_measurePreserving hT)⟫) +
      (∫ z, ‖diag e a (R z.2.1)‖^2 ∂P)*v^2 := by
  let L := diag e a
  let Y (z) := X z + v • L (R z)
  have hy : Measurable Y := hX.add ((L.measurable.comp hR).const_smul _)
  have hl : MemLp Y 2 (K ∘ₘ ν) :=
    hi.add ((hj.continuousLinearMap_comp L).const_smul _)
  have hp := conditional_support ν K hX hy hi hl
  have he (z) : Y z - X z = v • L (R z) := add_sub_cancel_left _ _
  simp only [he,real_inner_smul_right,integral_const_mul,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs] at hp
  have hc : ⟪scale a (coord e ((mixed_lp ν K X hX).comp_measurePreserving hT)),
        coord e ((latent_lp ν K hj).comp_measurePreserving hT)⟫ =
      ∫ z, ⟪S z,L (R z.2.1)⟫ ∂P := by
    rw [← coord_diag,coord_inner]
    have hi' := Heat.pair_int ((mixed_lp ν K X hX).continuousLinearMap_comp L)
      (latent_lp ν K hj)
    refine (hT.hasLaw.integral_comp hi'.aestronglyMeasurable).trans ?_
    exact integral_congr_ae (ae_of_all _ fun z => diag_symm e a (S z) (R z.2.1))
  rw [hc]
  unfold L at hp ⊢
  linarith only [hp]

end Six.OutputError
