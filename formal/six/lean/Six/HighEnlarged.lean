import Six.HighPartner
import Six.HighWarm

/-! # The pilot residual after disclosing two noisy signals

The initial residual and tag must have the measured posterior law.
The first new signal costs the weak residual energy. The second may
also contain the pilot error projected onto the tilted directions.
The Gaussian partner is independent of the enlarged tag.
-/

noncomputable section
namespace Six.PilotCharge

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
  Comparison HighExtras
open scoped ENNReal ProbabilityTheory

variable {n l m : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Ω → Tag x d} {V : Ω → Space d.dimV} {X : Ω → Space l} {Y : Ω → Space m}

local notation "Q" => Comparison.residual v i j

omit [IsProbabilityMeasure μ] in
theorem warm_loss_of_law (hs : Measurable S) (hv : Measurable V)
    (he : μ.map (fun ω => (S ω,V ω)) = (warm x k d s h).map (warmResidual x k d s)) :
    2 * HighExtras.loss μ (warmRef x d h.r) S V ≤ ENNReal.ofReal (h.W*Q) := by
  have hh := warm_loss x k d s h
  have hm := FineBlock.residual_meas d.symbol (tagMean_meas x k d s h)
  rw [loss_eq μ _ hs hv, he]
  rw [loss_eq _ _ (by fun_prop) hm.snd] at hh
  exact hh

local notation "P" => pair μ l m k.θ
local notation "R" => tag S X Y

set_option maxHeartbeats 450000 in
theorem enlarged (f : Frame) (hg : 0 < v.g) (hθ : 0 < k.θ)
    (hs : Measurable S) (hv : Measurable V)
    (he : μ.map (fun ω => (S ω,V ω)) = (warm x k d s h).map (warmResidual x k d s))
    (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖^2) μ) (hj : Integrable (fun ω => ‖Y ω‖^2) μ)
    (h₁ : (∫ ω, ‖X ω‖^2 ∂μ) ≤ i.eB)
    (h₂ : (∫ ω, ‖Y ω‖^2 ∂μ) ≤ 2*k.θ*f.B + 2*i.eB) :
    ∃ K : Kernel ((Ω × Space l) × Space m) (Space d.dimV), IsMarkovKernel K ∧
      MeasurePreserving Prod.fst (P ⊗ₘ K) P ∧
      MeasurePreserving (fun z => (R z.1,z.2)) (P ⊗ₘ K) (((P).map R).prod (warmRef x d h.r)) ∧
      Integrable (fun z => ‖V z.1.1.1-z.2‖^2) (P ⊗ₘ K) ∧
      (∫ z, ‖V z.1.1.1-z.2‖^2 ∂P ⊗ₘ K) ≤
        (v.g*v.r+h.r) * (h.W*Q+(k.θ⁻¹+2)*i.eB+2*k.θ*f.B) := by
  have hq := residual_nonneg v i j hg
  have hw : 0 ≤ h.W := zero_le_one.trans h.W_large
  have hh := twice μ (warmRef x d h.r) hs hv hx hy hθ hi hj h₁ h₂
    (warm_loss_of_law x k d s h μ hs hv he) (mul_nonneg hw hq)
  have heB := i.heB
  have hB := f.hB
  refine partner P d.basis (fun a => d.Q a + h.r) (S := R) (V := fun z => V z.1.1)
    (by unfold tag; fun_prop) (by fun_prop)
    (fun a => add_pos_of_nonneg_of_pos (variance_nonneg x k d s h a) h.r_pos)
    (fun a => add_le_add_left (variance_upper x k d s h a) h.r)
    (add_nonneg h.private_nonnegative h.r_pos.le) (by positivity) hh

end Six.PilotCharge
