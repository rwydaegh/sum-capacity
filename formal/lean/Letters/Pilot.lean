import Letters.Uniform
import Letters.ChannelInfo
import Letters.OperationalFano

/-! A pair of signal components and a public observation. The predictable
component is known from the label. The residual is orthogonal to it.
The choice of the label and of the physical coefficients is separate
from the four profiles used for the finite approximation. -/
noncomputable section

namespace Letters.Pilot

open MeasureTheory ProbabilityTheory Channel FourProfiles Real
open scoped RealInnerProductSpace

variable {n : ℕ}

structure Parts (n : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  W : Type
  [labelSpace : MeasurableSpace W]
  [borel : StandardBorelSpace W]
  D : Ω → W
  predict : W → Space n
  V : Ω → Space n
  mD : Measurable D
  mp : Measurable predict
  mV : Measurable V
  iM : Integrable (fun z => ‖predict (D z)‖^2) μ
  iV : Integrable (fun z => ‖V z‖^2) μ
  orthogonal : (∫ z, ⟪predict (D z), V z⟫ ∂μ) = 0

attribute [instance] Parts.space Parts.prob Parts.labelSpace Parts.borel

namespace Parts

variable (x : Parts n)

def M (z : x.Ω) := x.predict (x.D z)

theorem mM : Measurable x.M := x.mp.comp x.mD

def p := (∫ z, ‖x.M z‖^2 ∂x.μ) / n
def q := (∫ z, ‖x.V z‖^2 ∂x.μ) / n
def combo (a b : ℝ) (z : x.Ω) := a • x.M z + b • x.V z

def bounded (t : ℝ) : Prop := x.p ≤ 1 ∧ x.q ≤ 1 + 1/t

end Parts

def mask {W : Type} (b : Bool) (x : W) : W ⊕ Unit := if b then Sum.inl x else Sum.inr ()

def idx (u v : Bool) : Fin 4 :=
  if u then (if v then 0 else 1) else (if v then 2 else 3)

def leftFlag (i : Fin 4) : Bool := decide (i.val < 2)
def rightFlag (i : Fin 4) : Bool := decide (i.val % 2 = 0)

def labels (x y : Parts n) (u v : Bool) (z : x.Ω × y.Ω) :=
  (mask u (x.D z.1), mask v (y.D z.2))

def signal (x y : Parts n) (c : Coeff) (z : x.Ω × y.Ω) :=
  x.combo (c 0) (c 1) z.1 + y.combo (c 2) (c 3) z.2

def noise (n : ℕ) := Smoothed.entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))

/-- Doubled entropy per use relative to unit Gaussian noise, with variance r. -/
def H {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → W) (X : Ω → Space n) (r : ℝ) :=
  log r + 2 / (n:ℝ) * (Smoothed.entropyGiven μ L (fun z => (√r)⁻¹ • X z) - noise n)

def profile (t : ℝ) (x y : Parts n) : Profile :=
  fun i z => H (x.μ.prod y.μ) (labels x y (leftFlag i) (rightFlag i))
    (signal x y z.val.1) (variance t z)

def power (x y : Parts n) : Coeff := ![x.p,x.q,y.p,y.q]

def τ (l : ℝ) := (√(1+l^2))⁻¹

def coeff (c d l m : ℝ) (u v : Bool) : Coeff :=
  ![if u then 0 else c,c*τ l,if v then 0 else d,d*τ m]

def test (c d l m : ℝ) (u v : Bool) : Uniform.Test :=
  ⟨idx u v,idx false true,coeff c d l m u v,coeff 0 d l m false true⟩

def tests (c d l m : ℝ) : Uniform.Tests :=
  ⟨test c d l m true true, test c d l m false true,
    test c d l m true false, test c d l m false false⟩

end Letters.Pilot
