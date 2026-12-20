import Six.EntranceRealReading

/-! Subtract the same fixed dimension and kept-coordinate term from
both entropy curves. All derivatives and score conditions are unchanged. -/

noncomputable section
namespace Six.EntranceReal.Reading

open Comparison Comparison.TwoRows

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {a : Classes ι κ E Ω}
    {k : Constants} {v : Reference} {f : Frame} {i j : Row} {b : Heats}
    {H : ℝ → Type} [∀ u, NormedAddCommGroup (H u)] [∀ u, InnerProductSpace ℝ (H u)]

def normalize (r : Reading a k v f i j b H) (n cross : ℝ) :
    Reading a k v f i j b H where
  ψ u := r.ψ u - n - cross
  φ u := r.φ u - n - cross
  original := r.original
  trial := r.trial
  deriv u hu := ((r.deriv u hu).sub_const n).sub_const cross
  deriv_trial u hu := ((r.deriv_trial u hu).sub_const n).sub_const cross
  actual := r.actual
  projected := r.projected
  normal := r.normal
  gaussian := r.gaussian
  coupling u hu := by
    obtain ⟨D,h₁,h₂,h₃⟩ := r.coupling u hu
    exact ⟨D,h₁,h₂,by linarith only [h₃]⟩

end Six.EntranceReal.Reading
