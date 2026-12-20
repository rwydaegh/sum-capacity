import Six.OutputErrorLinear
import Six.OutputErrorFlow

/-! # Energy and centering of the physical coordinate fields

The noisy class-mean reading and the clean reading may be correlated.
Only their individual coordinate variances enter this bound. At zero
amplitude independence of the senders makes the residual orthogonal
to the linear correction.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real FineRotation Comparison Frames
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (e : OrthonormalBasis ι ℝ E) {X Y : Ω → E}

theorem axis_energy (hx : MemLp X 2 μ) (i : ι) :
    ‖coord e hx i‖^2 = ∫ z, ⟪e i,X z⟫^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coord_ae e hx i] with z hz
  rw [hz,Real.inner_apply,sq]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem axis_noise {T : Ω → E} {t : ℝ} (ht : 0 ≤ t) (hx : MemLp X 2 μ)
    (hT : MeasurePreserving T μ (stdGaussian E)) (h : ∀ z, X z = √t • T z) (i : ι) :
    ‖coord e hx i‖^2 = t := by
  rw [axis_energy]
  simp only [h,real_inner_smul_right,mul_pow,sq_sqrt ht,integral_const_mul]
  have he : (∫ z, ⟪e i,T z⟫^2 ∂μ) = 1 :=
    (hT.hasLaw.integral_comp (f := fun z => ⟪e i,z⟫^2) (by fun_prop)).trans
      (HeatBlocks.noise_second e i)
  rw [he,mul_one]

def linearField (c : ι → ℝ) (q p : ℝ) (U O N H : Ω → E) (z : Ω) :=
  diag e (fun i => (q+p)/(c i)^2) (diag e c (U z) + O z - N z) -
    p • diag e (fun i => (c i)⁻¹) (H z)

theorem initial_zero [IsProbabilityMeasure μ] {U O N H R : Ω → E}
    (c : ι → ℝ) (q p : ℝ) (hu : MemLp U 2 μ) (ho : MemLp O 2 μ)
    (hn : MemLp N 2 μ) (hh : MemLp H 2 μ) (hr : MemLp R 2 μ)
    (hi : IndepFun (linearField e c q p U O N H) R μ) (h₀ : (∫ z, R z ∂μ) = 0) :
    ⟪linearScore c q p (scale c (coord e hu) + coord e ho) (coord e hn) (coord e hh),
      coord e hr⟫ = 0 := by
  have ha := hu.continuousLinearMap_comp (diag e c)
  have hb := ((ha.add ho).sub hn).continuousLinearMap_comp (diag e (fun i => (q+p)/(c i)^2))
  have hc := hh.continuousLinearMap_comp (diag e (fun i => (c i)⁻¹))
  have hl : MemLp (linearField e c q p U O N H) 2 μ := hb.sub (hc.const_smul p)
  have he : coord e hl =
      linearScore c q p (scale c (coord e hu) + coord e ho) (coord e hn) (coord e hh) := by
    change coord e (hb.sub (hc.const_smul p)) = _
    rw [coord_sub e hb (hc.const_smul p),coord_smul e hc,coord_diag e hh,
      coord_diag e ((ha.add ho).sub hn),coord_sub e (ha.add ho) hn,coord_add e ha ho,coord_diag e hu]
    rfl
  rw [← he,coord_inner]
  have ht := hi.integral_bilin (hl.integrable (by norm_num)) (hr.integrable (by norm_num))
    (innerSL ℝ)
  rw [h₀,map_zero] at ht
  exact ht

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
    (b : OrthonormalBasis (active a w r) ℝ E) {j : Row} {f : Frame}

local notation "s₀" => sine a w r

theorem reading_difference {B m Z N : Ω → E} {t : ℝ}
    (hb : MemLp B 2 μ) (hm : MemLp m 2 μ) (hz : MemLp Z 2 μ) (hn : MemLp N 2 μ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hx : ∀ z, X z = diag b s₀ (B z + Z z)) (hy : ∀ z, Y z = diag b s₀ (m z + N z))
    (ht : 0 ≤ t) (ht' : t ≤ 2)
    {G : Ω → E} (hG : MeasurePreserving G μ (stdGaussian E)) (he : ∀ z, N z = √t • G z)
    (hZ : MeasurePreserving Z μ (stdGaussian E)) (hB : f.B = Frames.B a w)
    (hR : (∫ z, ‖B z-m z‖^2 ∂μ) ≤ j.eB) :
    ‖coord b hY - coord b hX‖ ≤ 3*(√f.B+√j.eB) := by
  have ha := coord_congr b hX ((hb.add hz).continuousLinearMap_comp (diag b s₀)) (ae_of_all _ hx)
  have hc := coord_congr b hY ((hm.add hn).continuousLinearMap_comp (diag b s₀)) (ae_of_all _ hy)
  rw [ha,hc,coord_diag b (hb.add hz),coord_diag b (hm.add hn),coord_add b hb hz,coord_add b hm hn]
  exact readings a w r _ _ _ _ ht' (axis_noise b ht hn hG he)
    (axis_noise b zero_le_one hz hZ (fun _ => by rw [sqrt_one,one_smul])) hB
    (by rw [← coord_sub b hb hm,coord_energy]; exact hR)

end Six.OutputError
