import Six.EntranceRealDraw

/-! Pair the posterior score with the signal, the residual and an
arbitrary square-integrable test of the observation. In the last
pairing it acts like the standardized Gaussian noise. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks FineDiagonal Letters Letters.Entropy
  Letters.Channel Comparison Comparison.TwoRows Finset Real
open scoped RealInnerProductSpace ProbabilityTheory

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (k : Constants) (v : Reference) (b : Heats) (u : ℝ) (j : κ)

local notation "γ" => stdGaussian (Space n)
local notation "D" => (Ω × ι) × Space n
local notation "T" => a.S k v b u

omit [MeasurableSingletonClass ι] in
theorem label_law : HasLaw (fun z : D => z.1.1) a.μ a.draw := by
  let := a.prob
  have hh : MeasurePreserving Prod.fst (a.μ ⊗ₘ a.posterior) a.μ :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  exact hh.hasLaw.fun_comp measurePreserving_fst.hasLaw

def Zaxis (z : D) := ⟪a.e j,a.residual k v b u z⟫

def Gaxis (z : D) := (√((T) j))⁻¹ * ⟪a.e j,z.2⟫

theorem Zaxis_lp : MemLp (a.Zaxis k v b u j) 2 a.draw :=
  (a.residual_lp k v b u).continuousLinearMap_comp (innerSL ℝ (a.e j))

omit [MeasurableSingletonClass ι] in
theorem Gaxis_lp : MemLp (a.Gaxis k v b u j) 2 a.draw :=
  (a.noise_draw_lp.continuousLinearMap_comp (innerSL ℝ (a.e j))).const_mul _

theorem draw_test (hs : ∀ i, 0 < (T) i) (g : Ω → Space n → ℝ)
    (hi : ∀ w i, MemLp (fun z => g w (a.Z k v b u w i z)) 2 γ)
    (hj : MemLp (fun z : D => g z.1.1 (a.residual k v b u z)) 2 a.draw) :
    (∫ z, a.coordinate k v b u j z * g z.1.1 (a.residual k v b u z) ∂a.draw) =
      ∫ z, a.Gaxis k v b u j z * g z.1.1 (a.residual k v b u z) ∂a.draw := by
  erw [a.draw_eq ((a.coordinate_lp k v b u j).integrable_mul hj),
    a.draw_eq ((a.Gaxis_lp k v b u j).integrable_mul hj)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have he := conditional_axis a.e (a.p w) (a.X w) T j hs
    (fun z => g w z • a.e j) (fun i => (hi w i).continuousLinearMap_comp (ContinuousLinearMap.toSpanSingleton ℝ (a.e j)))
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,a.e.norm_eq_one,one_pow,mul_one] at he
  exact he

theorem draw_center (q : Ω → ℝ) (hi : MemLp q 2 a.μ) :
    (∫ z, a.coordinate k v b u j z * q z.1.1 ∂a.draw) = 0 := by
  have hh : MemLp (fun z : D => q z.1.1) 2 a.draw := a.label_law.memLp_comp hi
  erw [a.draw_eq ((a.coordinate_lp k v b u j).integrable_mul hh)]
  simp only [Pi.mul_apply,coordinate,F,conditional_center,integral_zero]

theorem draw_response (hs : ∀ i, 0 < (T) i) :
    (∫ z, a.coordinate k v b u j z * a.Zaxis k v b u j z ∂a.draw) = 1 := by
  let := a.prob
  erw [a.draw_eq ((a.coordinate_lp k v b u j).integrable_mul (a.Zaxis_lp k v b u j))]
  simp only [Pi.mul_apply,coordinate,F,Zaxis,residual,Z,conditional_response _ _ _ _ _ hs,integral_const,
    probReal_univ,one_smul]

theorem draw_relative (l : Bool) :
    (∑ i ∈ univ.filter (fun i => a.row i = l), ∫ z,
      (a.coordinate k v b u i z - (target k v b u l)⁻¹ * a.Zaxis k v b u i z)^2 ∂a.draw) =
    a.score k v b u l := by
  rw [← a.pair_relative k v b u l]
  refine sum_congr rfl fun i _ => ?_
  have hi := ((a.coordinate_lp k v b u i).sub
    ((a.Zaxis_lp k v b u i).const_mul (target k v b u l)⁻¹)).integrable_sq
  exact a.draw_eq hi

def inputPower (l : Bool) :=
  ∑ i ∈ univ.filter (fun i => a.row i = l), ∫ z : D, ⟪a.e i,a.X z.1.1 z.1.2⟫^2 ∂a.draw

set_option maxHeartbeats 600000 in
theorem axis_second (hs : 0 < (T) j) :
    (∫ z, a.Zaxis k v b u j z ^ 2 ∂a.draw) =
      (∫ z : D, ⟪a.e j,a.X z.1.1 z.1.2⟫^2 ∂a.draw) + (T) j := by
  let := a.prob
  have he (y : Space n) :
      (∫ z, ⟪a.e j, y + rootMap a.e T z⟫ ^ 2 ∂γ) = ⟪a.e j,y⟫^2 + (T) j := by
    have hh := noise_lp a.e j
    have hi := (hh.const_mul (√((T) j))).integrable (by simp)
    simp only [rootMap,inner_add_right,FineRotation.diag_inner,add_sq]
    rw [integral_add ((integrable_const _).fun_add (hi.const_mul _))
      (hh.const_mul _).integrable_sq, integral_add (integrable_const _) (hi.const_mul _)]
    simp only [integral_const,probReal_univ,one_smul,integral_const_mul,
      noise_mean,mul_zero,add_zero,mul_pow,noise_second,mul_one,sq_sqrt hs.le]
  have hi : MemLp (fun z : D => ⟪a.e j,a.X z.1.1 z.1.2⟫) 2 a.draw :=
    a.X_lp.continuousLinearMap_comp (innerSL ℝ (a.e j))
  have hz := (a.Zaxis_lp k v b u j).integrable_sq
  have hh : Integrable (fun z : D => ⟪a.e j,a.X z.1.1 z.1.2⟫^2 + (T) j) a.draw :=
    hi.integrable_sq.add (integrable_const _)
  have hc : (∫ _ : D, (T) j ∂a.draw) = (T) j := by
    simp only [integral_const,probReal_univ,one_smul]
  have hr := integral_add hi.integrable_sq (integrable_const ((T) j))
  rw [hc] at hr
  rw [← hr]
  unfold draw at hz hh ⊢
  rw [integral_prod _ hz, integral_prod _ hh]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [integral_const,probReal_univ,one_smul]
    exact he (a.X z.1 z.2))

theorem row_second (hs : ∀ i, 0 < (T) i) (l : Bool) :
    (∑ i ∈ univ.filter (fun i => a.row i = l), ∫ z, a.Zaxis k v b u i z^2 ∂a.draw) =
      a.inputPower l + (univ.filter (fun i => a.row i = l)).card * variance k v b u l := by
  simp_rw [fun i => a.axis_second k v b u i (hs i)]
  rw [sum_add_distrib]
  refine congrArg (a.inputPower l + ·) ?_
  have he (i) (hi : i ∈ univ.filter (fun i => a.row i = l)) :
      (T) i = variance k v b u l := by unfold S; rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

end Six.EntranceReal.Classes
