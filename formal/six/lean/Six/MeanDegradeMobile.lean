import Six.MeanDegradeUnscale
import Six.RealStopFlow

/-! Coordinates of the moving signal on the high axes. Undoing the
two endpoint scales gives the original interference normalization,
separately on private and shared coordinates. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean CrossWeak
  HeatBlocks EntranceReal EntranceReal.Stop
open scoped ENNReal Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {Ω : Type}
    (σ : Space n ≃ᵐ (Space (count d w (!j)) × Space (lowSize d w)) × Space (highSize d w (!j)))
    (ha : ∀ u v, σ (u+v) = σ u + σ v)
    (hc : ∀ (c₀ : ℝ) u, σ (c₀ • u) = c₀ • σ u)
    (row : d.Index → Option Bool)

local notation "e" => T.disclosure.experiment
local notation "Y" => T.originalPair D.ξ (dA k v b) (dE v b)
local notation "E" => FrameLabel.direct d w (!j)
local notation "U" => parts d w (!j)
local notation "H" => factors row k v b
local notation "V" => RealFlow.extend row (fun _ => 1) (amp k v b b.ell)
local notation "Q₀" => mobile (Ω := Ω) D b σ ha hc H V

theorem mobile_coord {δ : ℝ} (hv : Valid v δ)
    (hσ : ∀ y, (σ y).2 = FrameLabel.project E U y)
    (z : Ω × (e).Ω) (i : d.Index) (hi : i ∈ U) (l : Bool)
    (hr : row i = some l) :
    ⟪E i,Q₀ z⟫ = √(interference k v l) / √(exp 1*b.ell) *
      (Y z.2).2 (Fintype.equivFin U ⟨i,hi⟩) := by
  let y := σ.symm (opposite D b z.2)
  have he : ⟪E i,y⟫ = (Y z.2).2 (Fintype.equivFin U ⟨i,hi⟩) := by
    have hh : FrameLabel.project E U y = (Y z.2).2 := by
      rw [← hσ]
      unfold y
      rw [MeasurableEquiv.apply_symm_apply]
      rfl
    rw [← hh]
    change _ = ⟪E ((Fintype.equivFin U).symm (Fintype.equivFin U ⟨i,hi⟩)).val,y⟫
    rw [Equiv.symm_apply_apply]
  have hs : (amplitude k v b l)⁻¹ * (√(factor k v b l))⁻¹ =
      √(interference k v l) / √(exp 1*b.ell) := by
    rw [← mul_inv_rev,signal_eq k v b hv,mul_inv_rev,inv_inv,div_eq_mul_inv]
  change ⟪E i,FineRotation.diag E (fun j => ((V) j)⁻¹)
    (inverseRoot E H y)⟫ = _
  rw [FineRotation.diag_inner,inverseRoot,FineRotation.diag_inner,he,← mul_assoc]
  simp only [factors,RealFlow.extend,hr]
  exact congrArg (· * (Y z.2).2 (Fintype.equivFin U ⟨i,hi⟩)) hs

end Six.MeanDegrade
