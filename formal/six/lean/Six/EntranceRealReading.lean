import Six.EntranceRealEntropy
import Six.EntranceRealTangent
import Six.EntranceRealRows

/-! The two output entropy curves before moment corrections.
The Hilbert space may be the L² space of a different coupling at
each time. Only within-row pairings appear. -/

noncomputable section
namespace Six.EntranceReal

open Set Real Comparison Comparison.TwoRows
open scoped RealInnerProductSpace

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (a : Classes ι κ E Ω)
    (k : Constants) (v : Reference) (f : Frame) (i j : Row) (b : Heats)
    {H : ℝ → Type} [∀ u, NormedAddCommGroup (H u)] [∀ u, InnerProductSpace ℝ (H u)]

/-- The trial score is taken after Gaussian replacement. Both entropy
functions include the unchanged marginal divergence of the side reading. -/
structure Reading (H : ℝ → Type) [∀ u, NormedAddCommGroup (H u)]
    [∀ u, InnerProductSpace ℝ (H u)] where
  ψ : ℝ → ℝ
  φ : ℝ → ℝ
  original : ∀ u, Bool → Scores (H u)
  trial : ∀ u, Bool → Scores (H u)
  deriv : ∀ u ∈ Icc b.ell 1,
    HasDerivAt ψ (∑ l, velocity k v b (original u) u l) u
  deriv_trial : ∀ u ∈ Icc b.ell (1-b.η₀),
    HasDerivAt φ (∑ l, velocity k v b (trial u) u l) u
  actual : ∀ u ∈ Icc b.ell 1, ∀ l,
    (original u l).Moments (base v l) (TwoRows.noise k v l) (length f j l)
      (target k v b u l) (noiseExcess v i j l) (signalExcess v j l)
  projected : ∀ u ∈ Icc b.ell 1, ∀ l,
    ‖(original u l).relative (target k v b u l)‖^2 = a.score k v b u l
  normal : ∀ u ∈ Icc b.ell (1-b.η₀), ∀ l,
    (trial u l).Moments (base v l) (TwoRows.noise k v l) (length f j l)
      (target k v b u l) 0 (signalExcess v j l)
  gaussian : ∀ u ∈ Icc b.ell (1-b.η₀), ∀ l,
    (trial u l).F = (target k v b u l)⁻¹ • (trial u l).Z
  coupling : ∀ u ∈ Icc b.ell (1-b.η₀), ∃ D : Bool → H u,
    (∀ l, ⟪(trial u l).Q,D l⟫ = 0 ∧
      ‖(trial u l).Z+D l‖^2 = noiseExcess v i j l + length f j l * target k v b u l) ∧
    (∑ l, ‖D l‖^2/target k v b u l) ≤ a.divergence k v b u ∧
    ψ u ≤ φ u + ∑ l, (2*⟪(trial u l).S,D l⟫ + ‖D l‖^2/target k v b u l)

theorem late_mem {u : ℝ} (hu : u ∈ Icc b.ell (1-b.η₀)) : u ∈ Icc b.ell 1 :=
  ⟨hu.1,hu.2.trans (sub_le_self _ b.η_pos.le)⟩

namespace Reading

variable {a k v f i j b} (r : Reading a k v f i j b H)
    (m : Smoothing k b) {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)

def R (u : ℝ) (l : Bool) :=
  (r.trial u l).penalty (speed k v b l) (base v l) (target k v b u l) (amp k v b u l)

include hv hg in
theorem R_nonneg (u : ℝ) (l : Bool) : 0 ≤ r.R u l :=
  (r.trial u l).penalty_nonneg _ _ (by linarith only [(speeds k v b hv hg l).1])
    (amplitudes k v b hv l).1

include m hv hg in
theorem derivative_le (hu : u ∈ Icc b.ell 1) (l : Bool) :
    adjusted k v f j b (noiseExcess v i j) (r.original u) u l ≤
      speed k v b l * (target k v b u l ^ 2 * a.score k v b u l) /
        (base v l * amp k v b u l ^ 2) := by
  have hb := (amplitudes k v b hv l).1
  have hβ := amp_pos k v b m hv hg hu l
  have ht := target_pos k v b m hv hg hu l
  have hc : 0 ≤ speed k v b l := by linarith only [(speeds k v b hv hg l).1]
  unfold adjusted correctionRate
  rw [(r.original u l).square (r.actual u hu l) hb hβ ht rfl (r.projected u hu l)]
  exact sub_le_self _ ((r.original u l).penalty_nonneg _ _ hc hb)

include m hv hg in
theorem trial_derivative (hu : u ∈ Icc b.ell (1-b.η₀)) :
    HasDerivAt (corrected k v f j b 0 r.φ) (-(∑ l, r.R u l)) u := by
  have hu' := late_mem b hu
  refine (flow k v f j b m hv hg 0 r.φ (r.trial u) hu' (r.deriv_trial u hu)).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ =>
    (r.trial u l).square_gaussian (r.normal u hu l) (amplitudes k v b hv l).1
      (amp_pos k v b m hv hg hu' l) (target_pos k v b m hv hg hu' l) rfl (r.gaussian u hu l) _

end Reading
end Six.EntranceReal
