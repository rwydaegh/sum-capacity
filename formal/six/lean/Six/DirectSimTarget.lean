import Six.LowActual
import Six.WeakBudget
import Six.FrameCleanRef

/-! The own-frame Gaussian readings used for the comparison at heat one. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Finset Comparison
  FrameLabel Frames TerminalRows PilotCharge HeatBlocks FineRotation
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)

def weak := univ.filter (fun i => tag d w i = (j,!j))

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "L" => lowSet x d w j v
local notation "p" => Fintype.card L
local notation "e" => FrameLabel.direct d w (!j)

def basis (a : ℕ) := EuclideanSpace.basisFun (Fin a) ℝ

def weakHeat (i : Fin l) :=
  WeakNoise.variance k v b - v.s * (Frames.s
    ((Fintype.equivFin S).symm i).val.1.val)^2

def scale (a c : ℝ) (i : Fin m) :=
  if i ∈ FrameCleanRef.shared d w (!j) then c else a

def highHeat (a c t : ℝ) (i : Fin m) :=
  if i ∈ FrameCleanRef.shared d w (!j) then t-c^2*(v.g*v.r) else t+a^2*k.θ

def weakSignal := FrameLabel.project e S

def highSignal (a c : ℝ) := (diag (basis m) (scale d w j a c)).toLinearMap.comp
  (FrameLabel.project e T)

def lowSignal := FrameLabel.project (terminalAxes x (design d w j x v)) L

def noises (a c t : ℝ) : Measure (Space l × Space m) :=
  (gaussian (basis l) (weakHeat d w j v k b)).prod
    (gaussian (basis m) (highHeat d w j v k a c t))

def target (a c t : ℝ) : Measure ((Space l × Space m) × Space p) :=
  (x.p.dist.prod ((noises d w j v k b a c t).prod (normal p 1))).map
    (fun z => ((weakSignal d w j (x.X z.1) + z.2.1.1,
      highSignal d w j a c (x.X z.1) + z.2.1.2),
      lowSignal d w j x v (x.X z.1) + z.2.2))

end Six.DirectSim
