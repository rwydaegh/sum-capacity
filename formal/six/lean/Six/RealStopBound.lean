import Six.RealStopSlots
import Six.EntranceRealFrame

/-! The two measured start inequalities in the common convention
where the frame index names the direct sender. -/

noncomputable section
namespace Six.EntranceReal.Stop

open Letters.Channel Real FrameCov Frames Comparison Comparison.TwoRows
  FrameBridge FrameLabel

variable {n : ℕ} (x y : Word n)

def StartBound {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (a : ℝ) (f : Frame) (i z : Row) : Prop :=
  i.Y ≤ kept v f i z + Kept.psi x y (FrameLabel.direct d w j) (tags d w j) k v a

variable (k : Constants) (v : Reference) (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ) (i z : Row)

local notation "w" => width k v.g
local notation "r" => measured₁ x y k v d a₁ i
local notation "s" => measured₂ x y k v d a₂ z
local notation "f" => common x y k v d

include hv in
theorem start₁ (ha : a₁^2 = v.g) :
    StartBound x y d w false k v a₁ f r s :=
  Kept.start₁ x y k v d hv a₁ a₂ i z ha

include hv in
theorem start₂ (ha : a₂^2 = v.g) :
    StartBound y x d w true k v a₂ f s r :=
  Kept.start₂ x y k v d hv a₁ a₂ i z ha

end Six.EntranceReal.Stop
