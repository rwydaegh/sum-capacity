import Six.MeanWindowHighAxes
import Six.MeanWindowHighGauss
import Six.MeanCovGeometry
import Six.FramePower

/-! The changed-frame covariance controls the unperturbed high
observation in every direction. Only private directions retain a pilot
noise term, whose second moment is small. -/

noncomputable section
namespace Six.MeanWindowHigh

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison FrameCov Real CrossWeak MeanCov
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (k : Constants) (v : Reference) (b : Heats)
    {δ : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

local notation "S" => parts d w (!j)
local notation "e" => FrameLabel.direct d w (!j)
local notation "m" => Fintype.card S
local notation "a" => dA k v b
local notation "c" => dE v b

theorem high_inner (α β : ℝ) (u : Space m) (z : Space n) :
    ⟪u,highSignal d w j α β z⟫ =
      ⟪direction e S (DirectSim.scale d w j α β) u,z⟫ :=
  (direction_inner e S (DirectSim.scale d w j α β) u z).symm

set_option maxHeartbeats 450000 in
theorem ideal_bounds (hv : Valid v δ)
    (hb : Bounds x v.g (lowProj d w j))
    (hc : ∀ z, ⟪z,sigma x v.g z⟫ ≤ 8*‖z‖^2)
    {M : Ω → x.I} (hp : MeasurePreserving M μ x.p.dist) (u : Space m) :
    1/16*‖u‖^2 ≤ (∫ ω, ⟪u,highSignal d w j a c (x.X (M ω))⟫^2 ∂μ) ∧
    (∫ ω, ⟪u,highSignal d w j a c (x.X (M ω))⟫^2 ∂μ) ≤ 24*‖u‖^2 := by
  let C := DirectSim.scale d w j a c
  let z := direction e S C u
  have he : (∫ ω, ⟪u,highSignal d w j a c (x.X (M ω))⟫^2 ∂μ) = ⟪z,x.cov z⟫ := by
    simp_rw [high_inner]
    exact (hp.hasLaw.integral_comp (measurable_of_finite
      (fun i => ⟪z,x.X i⟫^2)).aestronglyMeasurable).trans (axisPower_integral x z).symm
  have hL : ∀ i, v.g/4 ≤ (C i)^2 := by
    intro i
    unfold C DirectSim.scale
    split
    · exact lower_shared v b hv
    · exact lower_private k v b hv
  have hl : v.g/4*‖u‖^2 ≤ ‖z‖^2 := direction_lower e S hL u
  have hu : ‖z‖^2 ≤ 3*v.g*‖u‖^2 := direction_upper e S (scale_bound d w j v k b hv) u
  have h₁ := hb.high z (extend_ker e S (lowProj d w j) (high_axis d w j)
    (FineRotation.diag (DirectSim.basis m) C u))
  have h₂ := hc z
  rw [sigma_inner] at h₁ h₂
  rw [he]
  constructor <;> apply (mul_le_mul_iff_right₀ hv.hg).mp <;> linarith only [h₁,h₂,hl,hu]

set_option maxHeartbeats 450000 in
theorem pilot_bound (hv : Valid v δ) {ξ : Ω → Space n}
    (hz : MeasurePreserving ξ μ (stdGaussian (Space n))) (u : Space m) :
    (∫ ω, ⟪u,highSignal d w j a 0 (√k.θ • ξ ω)⟫^2 ∂μ) ≤ 3*v.g*‖u‖^2 := by
  let C := DirectSim.scale d w j a 0
  let z := direction e S C u
  have hl : ∀ i, (C i)^2 ≤ 3*v.g := by
    intro i
    unfold C DirectSim.scale
    split
    · linarith only [hv.hg]
    · exact dA_bound k v b hv
  have he : (∫ ω, ⟪z,ξ ω⟫^2 ∂μ) = ‖z‖^2 :=
    (hz.hasLaw.integral_comp (f := fun y => ⟪z,y⟫^2) (by fun_prop)).trans (std_moment z)
  simp_rw [high_inner,real_inner_smul_right,mul_pow,Real.sq_sqrt k.θ_nonneg]
  rw [integral_const_mul]
  change k.θ * (∫ ω, ⟪z,ξ ω⟫^2 ∂μ) ≤ _
  rw [he]
  exact (mul_le_of_le_one_left (sq_nonneg _) k.θ_le).trans (direction_upper e S hl u)

end Six.MeanWindowHigh
