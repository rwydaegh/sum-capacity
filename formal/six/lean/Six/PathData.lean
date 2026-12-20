import Six.HeatFlow
import Six.EulerPath

/-! A single block of the amplitude path. The label selects a translation
and the conditional law of a centered residual. Noise is independent of
the two indices. The Gaussian comparison keeps only the label. -/

noncomputable section

namespace Six.PathFlow

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

structure Model (n : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] where
  p : Law ι
  q : ι → Law κ
  V : ι → Space n
  Q : ι → Space n
  X : ι → κ → Space n
  centered : ∀ i, ∑ j, (q i).prob j • X i j = 0

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Pair the output score with a velocity of the centers. -/
def pairing (p : Law ι) (z h : ι → Space n) (t : ℝ) :=
  ∑ i, p.prob i * ∫ x, ⟪(√t)⁻¹ • score p (units (√t) z) ((√t)⁻¹ • z i + x), h i⟫
    ∂stdGaussian (Space n)

namespace Model

variable (d : Model n ι κ)

def joint : Law (ι × κ) where
  prob ij := d.p.prob ij.1 * (d.q ij.1).prob ij.2
  nonneg ij := mul_nonneg (d.p.nonneg _) ((d.q _).nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, Law.total]

def star (u : ℝ) (i : ι) := d.V i + u • d.Q i
def centers (u : ℝ) (ij : ι × κ) := d.star u ij.1 + d.X ij.1 ij.2
def Q2 := ∑ i, d.p.prob i * ‖d.Q i‖ ^ 2
def F2 (t : ℝ) := ∑ i, d.p.prob i * scaledFisher (√t) (d.q i) (d.X i)
def D (t T : ℝ) := ∑ i, d.p.prob i * Heat.D (d.q i) (d.X i) t T
def J (t T : ℝ) := ∑ i, d.p.prob i * Heat.J (d.q i) (d.X i) t T
def eZ (t T : ℝ) := ∑ i, d.p.prob i * (Heat.moment (d.q i) (d.X i) t - n*T)
def eQ (B A : ℝ) := d.Q2 - n * (B-A)

/-- Score square in the Gaussian comparison, with the factor B included. -/
def R (B u T : ℝ) :=
  B * ∑ i, d.p.prob i * ∫ x,
    ‖(√T)⁻¹ • score d.p (units (√T) (d.star u)) ((√T)⁻¹ • d.star u i + x) -
      (B*u)⁻¹ • (u • d.Q i + √T • x)‖^2 ∂stdGaussian (Space n)

end Model

end Six.PathFlow
