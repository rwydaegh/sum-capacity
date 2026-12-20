import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Letters.Entropy
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Entropy along a line of translates of one finite Gaussian mixture.
The displacement map L can include a projection and a change of units. -/
noncomputable section
namespace Letters.ShiftLaw
open MeasureTheory Entropy
open scoped RealInnerProductSpace
variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def mix (p : Law ι) (q : Law κ) : Law (ι × κ) where
  prob i := p.prob i.1 * q.prob i.2
  nonneg i := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum,q.total,p.total]

def center (p : Law ι) (x : ι → F) (i : ι) := x i - ∑ j, p.prob j • x j

def clouds (z : κ → E) (t : ι → E) (b : ℝ) (i : ι × κ) := z i.2 + b • t i.1

def score (q : Law κ) (z : κ → E) (y : E) := Score.negScore 1 (weight q E) z y

def row (q : Law κ) (z : κ → E) (t : ι → E) (b : ℝ) (i : ι) (y : E) :=
  pdf q z (y - b • t i)

def avg (p : Law ι) (r : ι → E → ℝ) (y : E) := ∑ i, p.prob i * r i y

def dot (p : Law ι) (r : ι → E → ℝ) (x : ι → F) (H : E → F) (y : E) :=
  ∑ i, p.prob i * r i y * ⟪H y, x i⟫

def kl (p : Law ι) (r : ι → E → ℝ) (y : E) :=
  ∑ i, p.prob i * r i y * (Real.log (r i y) - Real.log (avg p r y))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def info (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E) (b : ℝ) :=
  entropy (mix p q) (clouds z t b) - entropy q z

def fisher (q : Law κ) (z : κ → E) := ∫ y, pdf q z y * ‖score q z y‖^2

end Letters.ShiftLaw
