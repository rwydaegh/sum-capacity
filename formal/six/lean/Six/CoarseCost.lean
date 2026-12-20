import Six.Label

/-! Quadratic distortion for a description of a finite input.
The reconstruction assigned to each label need not be its conditional mean. -/

noncomputable section
namespace Six.Label
open Letters.Entropy
open scoped RealInnerProductSpace

variable {ι α : Type} [Fintype ι] [Fintype α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def risk (p : Law ι) (x : ι → E) (m : α → E) (k : ι → Law α) : ℝ :=
  ∑ i, p.prob i * ∑ a, (k i).prob a * ‖x i - m a‖ ^ 2

def classMean {p : Law ι} (s : Split p α) (x : ι → E) (a : α) : E :=
  ∑ i, (s.post a).prob i • x i

def spread {p : Law ι} (s : Split p α) (x : ι → E) : ℝ :=
  ∑ a, s.weight.prob a * ∑ i, (s.post a).prob i * ‖x i - classMean s x a‖ ^ 2

end Six.Label
