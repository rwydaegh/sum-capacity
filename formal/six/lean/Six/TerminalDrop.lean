import Six.TerminalPilot
import Six.TerminalAxes

/-! The divergence lost by heating only the pilot coordinates splits
into the marginal pilot drop and twice the conditional entropy change.
The fixed part coordinates have the same reference at both endpoints. -/

noncomputable section
namespace Six.PilotCharge

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
open Label MeasureTheory Real Finset
open scoped RealInnerProductSpace

variable {n : ℕ} (x : Word n) (d : Design x)

def terminalQ (q : Fin d.dimK → ℝ) : Fin d.dimK ⊕ Fin d.dimV → ℝ :=
  Sum.elim q (fun _ => 0)

local notation "I" => Fin d.dimK ⊕ Fin d.dimV
local notation "E" => EuclideanSpace.basisFun (Fin d.dimK) ℝ

private theorem pilot_centers (u : ℝ) :
    FineDiagonal.centers E (unitCenters x d) (fun _ => u) = midCenters x d u := by
  funext i
  exact FineRotation.diag_const E (√u)⁻¹ (unitCenters x d i)

private theorem pilot_energy (e : OrthonormalBasis I ℝ (Space n))
    (h : ∀ z i, ⟪e (.inl i), z⟫ = d.pilot z i) (i : Fin d.dimK) :
    HeatBlocks.energy e x.p x.X (.inl i) = HeatBlocks.energy E x.p (unitCenters x d) i := by
  simp only [HeatBlocks.energy,h,EuclideanSpace.basisFun_inner,unitCenters]

private theorem pilot_drop (e : OrthonormalBasis I ℝ (Space n))
    (S : ℝ → I → ℝ) (q : Fin d.dimK → ℝ) (τ : ℝ)
    (h : ∀ z i, ⟪e (.inl i), z⟫ = d.pilot z i)
    (hs : ∀ u i, S u (.inl i) = u) (hv : ∀ u i, S u (.inr i) = 1)
    (he : ∀ u, entropy x.p (FineDiagonal.centers e x.X (S u)) =
      entropy x.p (midCenters x d u) +
        ∫ y, gaussian d.symbol (midPrior x d u y).prob ∂midLaw x d u) :
    HeatBlocks.D e x.p x.X (terminalQ x d q) (S τ) -
      HeatBlocks.D e x.p x.X (terminalQ x d q) (S 1) =
      FramePilotRef.atHeat x d q τ - FramePilotRef.atHeat x d q 1 +
        2 * lateBonus x d τ 1 := by
  have he₁ : midCenters x d 1 = unitCenters x d := by
    funext i
    simp [midCenters,units]
  have hw : units (√(1:ℝ)) d.symbol = d.symbol := by
    funext i
    simp [units]
  rw [lateBonus,hw]
  simp only [FramePilotRef.atHeat,HeatBlocks.D,HeatBlocks.H,he,pilot_centers,
    Fintype.sum_sum_type,terminalQ,Sum.elim_inl,Sum.elim_inr,hs,hv,pilot_energy x d e h]
  unfold midPrior midLaw cleanPrior cleanLaw
  rw [he₁]
  unfold unitCenters
  ring

theorem terminalHeat_one : terminalHeat x d 1 = fun _ => 1 := by
  funext i
  cases i <;> rfl

/-- Only the pilot changes heat. The conditional entropy contribution
is doubled, as both reference divergences use doubled nats. -/
theorem terminal_drop (q : Fin d.dimK → ℝ) (τ : ℝ) :
    HeatBlocks.D (terminalAxes x d) x.p x.X (terminalQ x d q) (terminalHeat x d τ) -
      HeatBlocks.D (terminalAxes x d) x.p x.X (terminalQ x d q) (terminalHeat x d 1) =
      FramePilotRef.atHeat x d q τ - FramePilotRef.atHeat x d q 1 +
        2 * lateBonus x d τ 1 :=
  pilot_drop x d (terminalAxes x d) (terminalHeat x d) q τ (terminalAxes_inl x d)
    (fun _ _ => rfl) (fun _ _ => rfl) (terminal_entropy x d)

end Six.PilotCharge
