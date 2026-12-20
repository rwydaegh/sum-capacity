import Six.TerminalRefine

/-!
# Entropy at unequal pilot and residual variances

Normalize the pilot block only. The residual alphabet and code do not
change, so the two-block chain rule uses the original symbols with the
posterior from the normalized pilot.
-/

noncomputable section
namespace Six.PilotCharge

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open Six.Label MeasureTheory Real Finset
open scoped RealInnerProductSpace

variable {n : ℕ} (x : Word n) (d : Design x)

def terminalAxes : OrthonormalBasis (Fin d.dimK ⊕ Fin d.dimV) ℝ (Space n) :=
  OrthonormalBasis.ofRepr ((coordinates x d).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d.dimK ⊕ Fin d.dimV => ℝ)).symm)

theorem terminalAxes_inl (z : Space n) (i : Fin d.dimK) :
    ⟪terminalAxes x d (.inl i), z⟫ = d.pilot z i := by
  rw [← OrthonormalBasis.repr_apply_apply]
  rfl

theorem terminalAxes_inr (z : Space n) (i : Fin d.dimV) :
    ⟪terminalAxes x d (.inr i), z⟫ = d.part z i := by
  rw [← OrthonormalBasis.repr_apply_apply]
  rfl

def terminalHeat (u : ℝ) : Fin d.dimK ⊕ Fin d.dimV → ℝ :=
  Sum.elim (fun _ => u) (fun _ => 1)

variable (u : ℝ)

local notation "Z" => FineDiagonal.centers (terminalAxes x d) x.X (terminalHeat x d u)

theorem terminal_pilot (i : x.I) :
    d.pilot (Z i) = midCenters x d u i := by
  ext l
  rw [← terminalAxes_inl x d, FineDiagonal.centers, FineRotation.diag_inner,
    terminalAxes_inl]
  rfl

theorem terminal_part (i : x.I) :
    d.part (Z i) = d.part (x.X i) := by
  ext l
  rw [← terminalAxes_inr x d, FineDiagonal.centers, FineRotation.diag_inner,
    terminalAxes_inr]
  simp only [terminalHeat, Sum.elim_inr, sqrt_one, inv_one, one_mul]

private def normalizedWord : Word n where
  I := x.I
  p := x.p
  X := Z
  centered := by
    simp only [FineDiagonal.centers, ← map_smul, ← map_sum, x.centered, map_zero]

private def normalizedDesign : Design (normalizedWord x d u) where
  dimK := d.dimK
  dimV := d.dimV
  count := d.count
  pilot := d.pilot
  part := d.part
  dims := d.dims
  orthogonal := d.orthogonal
  code := d.code
  symbol := d.symbol
  unique := d.unique
  signal i := (d.signal i).trans (terminal_part x d u i).symm
  basis := d.basis
  Q := d.Q

theorem terminal_entropy :
    entropy x.p Z = entropy x.p (midCenters x d u) +
      ∫ y, gaussian d.symbol (midPrior x d u y).prob ∂midLaw x d u := by
  have he := joint_entropy (normalizedWord x d u) (normalizedDesign x d u)
  let z : x.I → Space d.dimK := fun i => d.pilot (Z i)
  change entropy x.p Z = entropy x.p z +
    ∫ y, gaussian d.symbol (pilotPrior x.p z d.code y).prob ∂output x.p z at he
  rw [show z = midCenters x d u from funext (terminal_pilot x d u)] at he
  exact he

end Six.PilotCharge
