import Six.OutputErrorConditional
import Six.OutputErrorCoordinates

/-! # Conditional Gaussian entropy and score moments

The label law is fixed throughout a heat interval. Its conditional
input distributions can be arbitrary probability measures with a
finite second moment on average.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Topology

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    {X : Ω → E}

local notation "γ" => stdGaussian E
local notation "P" => experiment ν K E

def amplitudeEntropy (X : Ω → E) (s : ℝ) :=
  2*Smoothed.conditional ν K (fun x => s • X x)

theorem amp_continuous (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) :
    Continuous (amplitudeEntropy ν K X) := by
  apply continuous_iff_seqContinuous.mpr
  intro u s hu
  obtain ⟨C,hC⟩ := (hu.pow 2).bddAbove_range
  refine tendsto_const_nhds.mul (Smoothed.tendsto_conditional (ν := ν) (K := K)
    (X := fun x => s • X x) (U := fun n x => u n • X x)
    (hX.const_smul s) (fun n => hX.const_smul (u n))
    (hi.norm.integrable_sq.const_mul C) ?_ ?_)
  · intro n x
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right (hC ⟨n,rfl⟩) (sq_nonneg _)
  · intro x
    exact hu.smul tendsto_const_nhds

theorem latent_orthogonal (hi : MemLp X 2 (K ∘ₘ ν)) :
    ⟪coord e (noise_lp ν K),coord e (latent_lp ν K hi)⟫ = 0 := by
  rw [coord_inner]
  have hp := Heat.pair_int (noise_lp ν K) (latent_lp ν K hi)
  unfold experiment at hp ⊢
  rw [Measure.integral_compProd hp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp (hi.integrable (by norm_num))] with b hb
  simp only [Kernel.prod_apply,Kernel.const_apply]
  have he : (∫ z, ⟪X z.1,z.2⟫ ∂(K b).prod γ) = ⟪∫ w, X w ∂K b,∫ z,z ∂γ⟫ :=
    integral_prod_bilin (innerSL ℝ) hb IsGaussian.integrable_id
  rw [integral_id_stdGaussian,inner_zero_right] at he
  exact (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)).trans he

theorem test_score (hX : Measurable X) :
    let S := coord e (mixed_lp ν K X hX)
    ⟪S,S⟫ = ⟪coord e (noise_lp ν K),S⟫ := by
  dsimp only
  rw [coord_inner,coord_inner]
  exact conditional_regression ν K hX (mixed_meas K X hX) (mixed_lp ν K X hX)

theorem test_output (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) (s : ℝ) :
    let S := coord e (mixed_lp ν K (fun x => s • X x) (hX.const_smul s))
    let N := coord e (noise_lp ν K)
    let Y := s • coord e (latent_lp ν K hi) + N
    ⟪S,Y⟫ = ⟪N,Y⟫ := by
  dsimp only
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    coord_inner,coord_inner,coord_inner,coord_inner]
  have hm := mixed_lp ν K (fun x => s • X x) (hX.const_smul s)
  have hn := noise_lp (E := E) ν K
  have hx := latent_lp ν K hi
  have hy : MemLp (fun z : B × Ω × E => s • X z.2.1 + z.2.2) 2 P :=
    (hx.const_smul s).add hn
  have he := conditional_regression ν K (X := fun x => s • X x) (hX.const_smul s)
    (G := Prod.snd) measurable_snd hy
  let L := mixed K (fun x => s • X x) ∘ view (fun x => s • X x)
  change (∫ z, ⟪L z,s • X z.2.1+z.2.2⟫ ∂P) =
    ∫ z, ⟪z.2.2,s • X z.2.1+z.2.2⟫ ∂P at he
  simp only [inner_add_right,real_inner_smul_right] at he
  have hh : MemLp L 2 P := hm
  rw [integral_add ((Heat.pair_int hh hx).const_mul _) (Heat.pair_int hh hn),
    integral_add ((Heat.pair_int hn hx).const_mul _) (Heat.pair_int hn hn),
    integral_const_mul,integral_const_mul] at he
  exact he

theorem amp_support (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) (s r : ℝ) :
    let S := coord e (mixed_lp ν K (fun x => s • X x) (hX.const_smul s))
    let A := coord e (latent_lp ν K hi)
    amplitudeEntropy ν K X r - amplitudeEntropy ν K X s ≤
      2*(r-s)*⟪S,A⟫ + ‖A‖^2 * (r-s)^2 := by
  dsimp only
  rw [coord_inner,coord_energy]
  have hh := conditional_support ν K (X := fun x => s • X x) (Y := fun x => r • X x)
    (hX.const_smul _) (hX.const_smul _) (hi.const_smul _) (hi.const_smul _)
  simp only [← sub_smul,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,integral_const_mul] at hh
  unfold amplitudeEntropy
  linarith only [hh]

end Six.OutputError
