import Six.WeakPartnerRealIndex
import Six.WeakPartnerRealHeat
import Six.HighJoint

/-! The projected terminal word equals the noise-free high reading.
The pilot identity holds on every sample. The conditional mean agrees
almost everywhere under the disclosure experiment. -/

noncomputable section
namespace Six.WeakPartnerReal

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge FrameLabel Frames
  DirectSim HighShared AngleGeometry AngleBridge CrossWeak Comparison
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats)

local notation "A" => active d w j
local notation "E" => AngleTerminal.indices d w
local notation "U" => parts d w (!j)
local notation "H" => FrameCleanRef.shared d w (!j)
local notation "p" => Fintype.card E
local notation "F" => FrameLabel.direct d w (!j)
local notation "α" => √(exp 1 * b.ell)
local notation "β" => (√(PhasePrice.P0 v.g v.s+k.θ))⁻¹
local notation "γ" => √(v.g / (v.z-v.g^2*v.r))

theorem pilot_scale : (α) * (β) = dA k v b := by
  rw [dA, sqrt_div (mul_pos (exp_pos _) b.ell_pos).le,div_eq_mul_inv]

theorem shared_scale : (α) * (γ) = dE v b := by
  rw [dE, ← sqrt_mul (mul_pos (exp_pos _) b.ell_pos).le,mul_div_assoc]

theorem projected_value (X : Space n) (u : V A) (z : Space p)
    (hu : ∀ a, u a = ⟪highAxis d w j a,X⟫) :
    WeakPartnerReal.project (positions d w j) b (AngleTerminal.pack ((β) • u) ((γ) • z)) =
      highSignal d w j (dA k v b) 0 X + dE v b • insertion d w (!j) z := by
  ext i
  have he : highSignal d w j (dA k v b) 0 X i =
      DirectSim.scale d w j (dA k v b) 0 i * ⟪F ((Fintype.equivFin U).symm i).val,X⟫ :=
    diag_apply (DirectSim.scale d w j (dA k v b) 0) (FrameLabel.project F U X) i
  rw [WeakPartnerReal.project,PiLp.smul_apply,smul_eq_mul,read_pack,PiLp.add_apply,he,
    PiLp.smul_apply,smul_eq_mul]
  change _ = _ + dE v b * inject d w (!j) z i
  by_cases h : i ∈ H
  · have hJ := (common_axis_index d w j i h).choose_spec
    have hi : inject d w (!j) z i = z (common_axis_index d w j i h).choose := by
      exact (congrArg (fun r => inject d w (!j) z r) hJ.symm).trans (at_idx _ _ _ _ _)
    rw [coordinate,dite_eq_left h,Sum.elim_inr,PiLp.smul_apply,smul_eq_mul,
      DirectSim.scale,ite_eq_left h,zero_mul,zero_add,hi,← mul_assoc,shared_scale]
  · rw [coordinate,dite_eq_right h,Sum.elim_inl,PiLp.smul_apply,smul_eq_mul,
      DirectSim.scale,ite_eq_right h,outside _ _ _ _ h,mul_zero,add_zero,hu,
      ← (private_axis d w j i h).choose_spec,← mul_assoc,pilot_scale]

end Six.WeakPartnerReal

namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real Comparison FrameBridge
  FrameLabel Frames AngleBridge AngleGeometry DirectSim HighShared CrossWeak WeakPartnerReal
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "e" => T.disclosure.experiment
local notation "A" => highAxis d w j
variable (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
local notation "a" => dA k v b
local notation "c" => dE v b

theorem projected_law (hξ : ∀ ω i, ⟪A i, ξ ω⟫ = (e).noise ω i) :
    (e).law.map (fun ω => highSignal d w j a 0 (T.pilotWord ξ ω) +
      warmNoise d w j c (T.directMean ω)) =
    (MeanDegrade.original e k v A).map (WeakPartnerReal.project (positions d w j) b) := by
  erw [MeanDegrade.original,Measure.map_map (project_meas (positions d w j) b)
    (MeanDegrade.measurable_word e k v A)]
  apply Measure.map_congr
  filter_upwards [HighShared.conditional T] with ω hω
  have hu (i : active d w j) :
      (axes x A ((e).msg ω) + √k.θ • (e).noise ω) i = ⟪A i,T.pilotWord ξ ω⟫ := by
    rw [pilotWord,inner_add_right,real_inner_smul_right,hξ]
    rfl
  change restriction d w j (T.directMean ω) = (e).mean ω at hω
  erw [warmNoise,hω]
  exact (projected_value d w j k v b _ _ ((e).mean ω) hu).symm

end Six.FrameClean.Table
