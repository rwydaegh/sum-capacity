import Six.EntranceRealReading
import Six.EntranceRealBounds

/-! Assemble the entrance path using the measured heat flow of the
enlarged posterior. The comparison at an intermediate time follows
by subtracting the two moment corrections inside the coupling. -/

noncomputable section
namespace Six.EntranceReal.Reading

open Set Real Comparison Comparison.TwoRows
open scoped RealInnerProductSpace

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {a : Classes ι κ E Ω}
    {k : Constants} {v : Reference} {f : Frame} {i j : Row} {b : Heats}
    {H : ℝ → Type} [∀ u, NormedAddCommGroup (H u)] [∀ u, InnerProductSpace ℝ (H u)]
    (r : Reading a k v f i j b H) (m : Smoothing k b)
    {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)

include hv hg m in
theorem tangent (hu : u ∈ Icc b.ell (1-b.η₀)) :
    ∃ d q : Bool → ℝ,
      (∀ l, 0 ≤ q l ∧ speed k v b l * base v l * d l ^ 2 ≤
        r.R u l * target k v b u l * q l) ∧
      (∑ l, q l) ≤ a.divergence k v b u ∧
      corrected k v f j b (noiseExcess v i j) r.ψ u ≤
        corrected k v f j b 0 r.φ u + ∑ l, (2*d l + q l) := by
  obtain ⟨D,hD,hq,ht⟩ := r.coupling u hu
  let d (l : Bool) :=
    ⟪(r.trial u l).difference (base v l) (amp k v b u l) (target k v b u l),D l⟫
  let q (l : Bool) := ‖D l‖^2 / target k v b u l
  have hp := target_pos k v b m hv hg (late_mem b hu)
  refine ⟨d,q,?_,hq,?_⟩
  · intro l
    have hc : 0 ≤ speed k v b l := by linarith only [(speeds k v b hv hg l).1]
    exact ⟨div_nonneg (sq_nonneg _) (hp l).le, (r.trial u l).pairing_bound
      (D l) (amplitudes k v b hv l).1 hc (hp l) _⟩
  have h : (∑ l, (2*⟪(r.trial u l).S,D l⟫ + ‖D l‖^2/target k v b u l)) -
        (∑ l, correction k v f j b (noiseExcess v i j) u l) ≤
      (∑ l, (2*d l + q l)) - (∑ l, correction k v f j b 0 u l) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have he := (r.trial u l).cancellation (D l) (r.normal u hu l)
      (amplitudes k v b hv l).1 (amp_pos k v b m hv hg (late_mem b hu) l) (hp l)
      (r.gaussian u hu l) (hD l).1 (hD l).2
    simp only [d,q,correction,Pi.zero_apply,zero_div]
    linarith only [he]
  unfold corrected
  linarith only [ht,h]

def data (h₁ : a.divergence k v b 1 ≤ initialLoss k v i + disclosure k f j)
    (h₂ : ∀ u ∈ Icc b.ell (1-b.η₀), a.divergence k v b u ≤ lateLoss k v f i j b m)
    (h : Valid v δ) (h' : 5*v.g ≤ b.η₀) :
    EulerPath.Data (base v) (TwoRows.noise k v) (speed k v b) v.g b.η₀
      (initialLoss k v i + disclosure k f j) (lateLoss k v f i j b m)
      (corrected k v f j b (noiseExcess v i j) r.ψ)
      (corrected k v f j b 0 r.φ) where
  F u := ∑ l, adjusted k v f j b (noiseExcess v i j) (r.original u) u l
  D := a.divergence k v b
  J := a.score k v b
  R := r.R
  nonneg u _ := a.score_nonneg k v b u
  projection := a.score_projection k v b m h h'
  flow u hu := flow k v f j b m h h' _ _ _ hu (r.deriv u hu)
  square u hu := Finset.sum_le_sum fun l _ => r.derivative_le m h h' hu l
  drop u hu := a.drop k v b m h h' ⟨by
    unfold Heats.ell
    linarith only [hu.1, h',h.hg], hu.2⟩
  initial := h₁
  lower := a.divergence_nonneg k v b m h h' ⟨by
    unfold Heats.ell
    linarith only [h',h.hg], sub_le_self _ h.hg.le⟩
  star _ hu := r.trial_derivative m h h' hu
  star_nonneg u _ := r.R_nonneg h h' u
  tangent u hu := by
    obtain ⟨d,q,hd,hq,he⟩ := r.tangent m h h' hu
    exact ⟨d,q,hd,hq.trans (h₂ u hu),he⟩

end Six.EntranceReal.Reading
