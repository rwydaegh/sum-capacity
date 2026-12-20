import Six.Basic
import Letters.FiniteLabels
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A finite random label is specified by its law and the posterior law of
the letter in each class. The barycentre is the original law. The observation
uses unit Gaussian noise, so a word at noise variance r enters as x / √r.
The two information quantities use doubled total nats. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy

variable {ι : Type} [Fintype ι]

structure Split (p : Law ι) (α : Type) [Fintype α] where
  weight : Law α
  post : α → Law ι
  mix : ∀ i, ∑ a, weight.prob a * (post a).prob i = p.prob i

def disc (p : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussian (x : ι → E) (p : ι → ℝ) : ℝ := FiniteLabels.entropy x p

variable {p : Law ι} {α : Type} [Fintype α]

def Split.inputInfo (s : Split p α) : ℝ :=
  2 * (disc p.prob - ∑ a, s.weight.prob a * disc (s.post a).prob)

def Split.outputInfo (s : Split p α) (x : ι → E) : ℝ :=
  2 * (gaussian x p.prob - ∑ a, s.weight.prob a * gaussian x (s.post a).prob)

def Split.Optimal (s : Split p α) (x : ι → E) (c : ℝ) : Prop :=
  ∀ {β : Type} [Fintype β] (t : Split p β),
    c * t.outputInfo x - (c - 1) * t.inputInfo ≤
    c * s.outputInfo x - (c - 1) * s.inputInfo

def NoGain (x : ι → E) (c : ℝ) (p : Law ι) : Prop :=
  ∀ {β : Type} [Fintype β] (t : Split p β),
    c * t.outputInfo x ≤ (c - 1) * t.inputInfo

theorem gaussian_eq (x : ι → E) (p : Law ι) :
    gaussian x p.prob = Entropy.entropy p x :=
  FiniteLabels.entropy_eq x p

end Six.Label
