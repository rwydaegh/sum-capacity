import Six.CrossWeakMiddle
import Six.CrossWeakLaw
import Six.CrossWeakMove

/-! # The angular change as a coupling of the actual receiver observations

The sender j interferes at receiver !j. The law on the left is computed
by processing that receiver's output and adding independent noises.
-/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison Frames FrameCov FrameBridge HeatBlocks WeakNoise TerminalRows
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a u : ℝ) {δ : ℝ}

local notation "w" => width k v.g
local notation "S" => weakSet x y k v d (!j)
local notation "T" => parts d w (!(!j))
local notation "m" => Fintype.card T
local notation "l" => Fintype.card S
local notation "X" => own x y (!j)
local notation "Y" => own x y j
local notation "Z" => project (axes x y k v d (!j)) S
local notation "W" => highSignal d w (!j) (dA k v b) (dE v b)
local notation "L" => normal l (VB k v b)
local notation "N" => gaussian (DirectSim.basis m) (totalHeat d w (!j) k v b)
local notation "R" => supplement d w (!j) k v b
local notation "G" => processHigh d w (!j) k v b
local notation "J" => switched d w (!j) (dA k v b) (dE v b)

def rotatedLaw :=
  pair ((X).p.dist.prod (Y).p.dist)
    (fun z => Z ((X).X z.1) + newFirst x y k v d j u z.2)
    (fun z => W ((X).X z.1) + u • J ((Y).X z.2)) L N

theorem middle_scaled (i : (Y).I) :
    ‖u • W ((Y).X i) - u • J ((Y).X i)‖^2 =
    ‖oldMiddle x y k v b d j u i - newMiddle x y k v b d j u i‖^2 := by
  rw [← smul_sub, norm_smul,mul_pow, middle_distance]
  unfold oldMiddle newMiddle
  rw [← smul_sub,norm_smul,mul_pow,norm_mul,mul_pow,mul_assoc,Real.norm_eq_abs (dA k v b), sq_abs]
  cases j <;> rfl

theorem physical (hv : Valid v δ) (hf : Fits b v.g) (ha : a^2 = v.g) (hu : u^2 = v.g)
    (hc : Capped v.g 8 x y) (i z : Row) (hD : z.D = D x y k v d j a) (hT : 0 ≤ z.T) :
    Move (WeakNoise.read (received x y k v d (!j) u) R G (extra v (WeakNoise.variance k v b)))
      (rotatedLaw x y k v b d j u) (64 * weakError v (common x y k v d) i z) := by
  rw [← startLaw_eq x y k v b d (!j) u hv hf]
  have h := move_pair (X).p.dist (Y).p.dist L N
    (fun r => Z ((X).X r)) (fun r => W ((X).X r))
    (oldFirst x y k v d j u) (newFirst x y k v d j u)
    (fun r => u • W ((Y).X r)) (fun r => u • J ((Y).X r))
    (K := 64 * weakError v (common x y k v d) i z) (by
      simp_rw [middle_scaled]
      exact change x y k v b d j a u hv ha hu hc i z hD hT)
  cases j <;> exact h

end Six.CrossWeak
