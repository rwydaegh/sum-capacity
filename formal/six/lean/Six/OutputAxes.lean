import Six.OutputAxesPair
import Six.OutputAxesLow

/-! The two readings of the high output are the full direct part and
the active coordinates of the direct pilot. The complementary pilot
coordinates have already been retained by the low replacement. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison PilotCharge
open scoped Classical

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "A" => lowSet y d w j v
local notation "f" => terminalAxes y (design d w j y v)
local notation "X" => design d w (!j) x v
local notation "b" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK X)) ℝ
local notation "T" => activeSet x d w (!j) v
local notation "r" => Fintype.card ((A)ᶜ : Finset _)
local notation "u" => Fintype.card (parts d w (!j))
local notation "m" => dimA x d w (!j) v

private theorem dims_of_low {s t a c h p : ℕ} (E : Space s ≃ₗᵢ[ℝ] Space t)
    (hs : a+s = n) (ht : t+c = p) (hp : p+h = n) :
    a = h+c := by
  have he : s = t := by
    simpa only [Space,finrank_euclideanSpace_fin] using E.toLinearEquiv.finrank_eq
  omega

theorem highChange_size : r = u + m :=
  dims_of_low (lowChange x y d w j v) (FrameLabel.dimensions f A)
    (FrameLabel.dimensions b T) (X).dims

private theorem energy_of_low {s t : ℕ} (E : Space s ≃ₗᵢ[ℝ] Space t)
    {z : Space s} {z' : Space t} {a c h p q : ℝ} (he : E z = z')
    (hs : a+‖z‖^2 = q) (ht : ‖z'‖^2+c = p) (hp : p+h = q) :
    h+c = a := by
  rw [← he,LinearIsometryEquiv.norm_map] at ht
  linarith only [hs,ht,hp]

private def highPair : PairChange (project f (A)ᶜ) (X).part
    ((project b T).comp (X).pilot) :=
  pairChange _ _ _ (complement_onto f A) (highChange_size x y d w j v)
    (fun z => energy_of_low (lowChange x y d w j v) (lowChange_apply x y d w j v z)
      (FrameLabel.orthogonal f A z) (FrameLabel.orthogonal b T ((X).pilot z))
      ((X).orthogonal z))

def highChange : Space r ≃ᵐ Space u × Space m := (highPair x y d w j v).equiv

local notation "F" => highChange x y d w j v

theorem highChange_apply (z : Space n) :
    (F) (project f (A)ᶜ z) = ((X).part z,project b T ((X).pilot z)) :=
  (highPair x y d w j v).read z

theorem highChange_add (z z' : Space r) :
    (F) (z+z') = (F) z + (F) z' := (highPair x y d w j v).add z z'

theorem highChange_smul (a : ℝ) (z : Space r) :
    (F) (a • z) = a • (F) z := (highPair x y d w j v).smul a z

theorem highChange_norm (z : Space r) :
    ‖((F) z).1‖^2 + ‖((F) z).2‖^2 = ‖z‖^2 := (highPair x y d w j v).norm z

theorem highChange_normal (q : ℝ) :
    (normal r q).map F = (normal u q).prod (normal m q) :=
  (highPair x y d w j v).normal_map q

end Six.OutputSecond
