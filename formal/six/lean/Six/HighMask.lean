import Six.HighInsert

/-! # The common component inside a scaled high observation

Insert the shared coordinates in the order of the high axes.
The resulting Gaussian reference has variance zero on the
other axes, including the case of an empty shared block.
-/

noncomputable section
namespace Six.HighShared

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry Finset
  DirectSim HeatBlocks FineRotation
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)

local notation "E" => AngleTerminal.indices d w
local notation "m" => Fintype.card E
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card T
local notation "ι" => idx d w (!j)
local notation "J" => insertion d w (!j)

theorem diag_apply {p : ℕ} (a : Fin p → ℝ) (z : Space p) (i : Fin p) :
    diag (basis p) a z i = a i * z i := by
  have he (u : Space p) : u i = ⟪basis p i,u⟫ := by
    rw [← OrthonormalBasis.repr_apply_apply]
    rfl
  rw [he,diag_inner,← he]

theorem scale_only (c : ℝ) (z : Space l) :
    c • J (restriction d w (!j) z) = diag (basis l) (DirectSim.scale d w j 0 c) z := by
  ext i
  rw [diag_apply, PiLp.smul_apply,smul_eq_mul,DirectSim.scale]
  change c * inject d w (!j) (restriction d w (!j) z) i = _
  split
  next h =>
    rw [← image] at h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    rw [at_idx]
    rfl
  next h => rw [outside _ _ _ _ h,zero_mul,mul_zero]

theorem inserted_normal {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    MeasurePreserving (fun z => c • J z) (normal m r)
      (gaussian (basis l) (fun i => (DirectSim.scale d w j 0 c i)^2*r)) := by
  have hm : Measurable (fun z => c • J z) :=
    (J).continuous_of_finiteDimensional.measurable.const_smul c
  have hh := from_normal d w (!j) r
  have he : (fun z => c • J z) ∘ restriction d w (!j) =
      diag (basis l) (DirectSim.scale d w j 0 c) := funext (scale_only d w j c)
  refine ⟨hm,?_⟩
  rw [← hh.map_eq, Measure.map_map hm hh.measurable,he]
  refine (scale_normal _ ?_).map_eq
  intro i
  unfold DirectSim.scale
  split <;> first | exact hc | exact le_rfl

theorem signal (x : Word n) (v : Reference) (a c : ℝ) (z : Space n) :
    highSignal d w j a c z = highSignal d w j a 0 z +
      c • J (restriction d w (!j) ((design d w (!j) x v).part z)) := by
  erw [scale_only]
  let h := FrameLabel.project (FrameLabel.direct d w (!j)) (parts d w (!j)) z
  change diag (basis l) (DirectSim.scale d w j a c) h =
    diag (basis l) (DirectSim.scale d w j a 0) h + diag (basis l) (DirectSim.scale d w j 0 c) h
  ext i
  simp only [PiLp.add_apply,diag_apply,DirectSim.scale]
  split <;> simp

end Six.HighShared
