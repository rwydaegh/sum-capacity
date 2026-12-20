import Six.OutputErrorBlock

/-! # Square integrable random vectors in the frame coordinates

The product of two fields uses the common probability law of the
observation. This identification keeps their correlation, including
the correlation of the score with the displaced residual.
-/

noncomputable section
namespace Six.OutputError

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

variable {E Ω ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (e : OrthonormalBasis ι ℝ E) {X Y : Ω → E}

def coord (hX : MemLp X 2 μ) : Block ι (Lp ℝ 2 μ) :=
  WithLp.toLp 2 (fun i => (hX.continuousLinearMap_comp (innerSL ℝ (e i))).toLp _)

theorem coord_ae (hX : MemLp X 2 μ) (i : ι) :
    coord e hX i =ᵐ[μ] fun w => ⟪e i,X w⟫ :=
  (hX.continuousLinearMap_comp (innerSL ℝ (e i))).coeFn_toLp

theorem coord_inner (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ⟪coord e hX,coord e hY⟫ = ∫ w, ⟪X w,Y w⟫ ∂μ := by
  have he (w) : ⟪X w,Y w⟫ = ∑ i, ⟪e i,X w⟫*⟪e i,Y w⟫ := by
    rw [← e.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm (e i) (X w)]
  have hi (i) : Integrable (fun w => ⟪e i,X w⟫*⟪e i,Y w⟫) μ :=
    (hX.continuousLinearMap_comp (innerSL ℝ (e i))).integrable_mul
      (hY.continuousLinearMap_comp (innerSL ℝ (e i)))
  simp_rw [he]
  rw [PiLp.inner_apply,integral_finsetSum _ (fun i _ => hi i)]
  refine sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coord_ae e hX i,coord_ae e hY i] with w hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem coord_energy (hX : MemLp X 2 μ) :
    ‖coord e hX‖^2 = ∫ w, ‖X w‖^2 ∂μ := by
  simpa only [real_inner_self_eq_norm_sq] using coord_inner e hX hX

theorem coord_diag (hX : MemLp X 2 μ) (a : ι → ℝ) :
    coord e (hX.continuousLinearMap_comp (FineRotation.diag e a)) =
      scale a (coord e hX) := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  rw [scale_apply]
  filter_upwards [coord_ae e (hX.continuousLinearMap_comp (FineRotation.diag e a)) i,
    Lp.coeFn_smul (a i) (coord e hX i),coord_ae e hX i] with w hz hs hx
  rw [hz,hs,Pi.smul_apply,hx,smul_eq_mul,FineRotation.diag_inner]

theorem coord_sub (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    coord e (hX.sub hY) = coord e hX - coord e hY := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  rw [PiLp.sub_apply]
  filter_upwards [coord_ae e (hX.sub hY) i,Lp.coeFn_sub (coord e hX i) (coord e hY i),
    coord_ae e hX i,coord_ae e hY i] with w hz hs hx hy
  rw [hz,hs,Pi.sub_apply,Pi.sub_apply,hx,hy,inner_sub_right]

end Six.OutputError
