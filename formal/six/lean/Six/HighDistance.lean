import Six.DirectSimPhysical

/-! # Squared distance between the two high readings

Both observations use the same pilot and independent increment.
The shared directions are the only ones which move.
-/

noncomputable section
namespace Six.HighShared

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim CrossWeak
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
  (w : ℝ) (j : Bool)
local notation "m" => Fintype.card (parts d w (!j))
local notation "q" => Fintype.card (parts d w j)

theorem warm_distance (c : ℝ) (X Y : Space q) (V Z : Space m) :
    ‖(V + warmNoise d w j c Y + Z) - (V + warmNoise d w j c X + Z)‖^2 ≤
      c^2 * ‖X-Y‖^2 := by
  rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,norm_sub_rev]
  unfold warmNoise
  rw [← smul_sub,← map_sub,← map_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sq]
  exact mul_le_mul_of_nonneg_left (contract d w j _) (sq_nonneg _)

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} {π : Ω → Ξ}
    {p : ℕ} {X Y : Ω → Space p} {D : Ξ → ℝ} {a L : ℝ}

theorem scaled_cost (hp : MeasurePreserving π μ ρ)
    (hx : Measurable X) (hy : Measurable Y) (hi : Integrable D ρ)
    (hd : ∀ u, ‖Y u - X u‖^2 ≤ a^2 * D (π u)) (hl : (∫ z, D z ∂ρ) ≤ L) :
    Integrable (fun u => ‖Y u-X u‖^2) μ ∧ (∫ u, ‖Y u-X u‖^2 ∂μ) ≤ a^2 * L := by
  have hh : Integrable (fun u => a^2 * D (π u)) μ :=
    (hp.integrable_comp_of_integrable hi).const_mul _
  have hk : Integrable (fun u : Ω => ‖Y u - X u‖^2) μ := by
    refine hh.mono' (by fun_prop) (ae_of_all _ (fun u => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hd u
  refine ⟨hk,(integral_mono hk hh hd).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((hp.hasLaw.integral_comp hi.aestronglyMeasurable).trans_le hl) (sq_nonneg _)

end Six.HighShared
