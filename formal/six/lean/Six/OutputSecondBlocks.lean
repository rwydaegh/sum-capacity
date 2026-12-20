import Six.OutputSecondContinue

/-! The three blocks of the actual receiver, in direct word order.
The same rearrangements apply to both words and to the Gaussian
reference. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison PilotCharge MeasureTheory
open scoped Classical

variable {n l r m : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

structure Arrangement (y : Word n) (e : OrthonormalBasis κ ℝ (Space n)) (A₀ : Finset κ)
    (l r m : ℕ) where
  pilot : PilotView x d w (!j) v l m
  rest : x.I → Space r
  low : Space (Fintype.card A₀) ≃ₗᵢ[ℝ] Space l
  high : Space (Fintype.card (A₀ᶜ : Finset κ)) ≃ᵐ Space r × Space m
  size : Fintype.card (A₀ᶜ : Finset κ) = r + m
  energy : ∀ z, ‖(high z).1‖^2 + ‖(high z).2‖^2 = ‖z‖^2
  lowNormal : ∀ t, (normal (Fintype.card A₀) t).map low.toMeasurableEquiv = normal l t
  highNormal : ∀ t, (normal (Fintype.card (A₀ᶜ : Finset κ)) t).map high = (normal r t).prod (normal m t)
  lowWord : ∀ i, low (project e A₀ (x.X i)) = pilot.lo i
  highWord : ∀ i, high (project e (A₀)ᶜ (x.X i)) = (rest i,pilot.act i)
  add : ∀ z z', high (z+z') = high z + high z'
  smul : ∀ (a : ℝ) z, high (a • z) = a • high z

abbrev Blocks (l r m : ℕ) := Arrangement x d w j v y (terminalAxes y (design d w j y v))
  (lowSet y d w j v) l r m

variable {x y d w j v} {e : OrthonormalBasis κ ℝ (Space n)} {A₀ : Finset κ}

def Arrangement.clean (b : Arrangement x d w j v y e A₀ l r m) :=
  (y.law 1).map (fun z => b.high (project e (A₀)ᶜ z))

end Six.OutputSecond
