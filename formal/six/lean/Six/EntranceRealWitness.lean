import Six.EntranceRealPath

/-! A constructor for the entrance field of the paired comparison.
The measured energy is supplied last, so the two receiver-specific
energy identities can be used without changing the observation. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory Set Real Letters.ShiftLaw Comparison Comparison.TwoRows

variable {ι κ E Ω ι' κ' E' Ω' : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {a : Classes ι κ E Ω}
    [Fintype ι'] [Fintype κ'] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace Ω'] (d : Classes ι' κ' E' Ω') (Q : κ' → ℝ)
    {k : Constants} {v : Reference} {f : Frame} {i j : Row} {b : Heats}
    {H : ℝ → Type} [∀ u, NormedAddCommGroup (H u)] [∀ u, InnerProductSpace ℝ (H u)]
    (x : Reading a k v f i j b H) (m : Smoothing k b)
    {δ r ρ : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)

include hv hg in
/-- The extra observation is charged at the initial heat by its
disclosure cost. At later heats it is charged by the less noisy
observation of the other sender alone. -/
theorem witness (o : Observation) (hr : 0 < r) (hr' : 8*r ≤ b.η₀)
    (hρ : 0 ≤ ρ) (hd : ρ ≤ 1) (hs : 18*v.g ≤ ρ*r)
    (hδ : 96/r*ρ ≤ k.res) (hl : 1 ≤ m.late)
    (hc : ∀ᵐ w ∂a.μ, Heat.Correlation (a.q w) (units (√((1+v.g)*r)) (a.X w)) ρ)
    (hE : a.sharedCost v ≤ i.Dstar) (hB : a.privateCost ≤ i.eB)
    (hQ : ∀ z, 0 ≤ Q z) (hQ' : ∀ z, Q z ≤ r)
    (hw : d.heated Q r ≤ m.warm * residual v i j + disclosure k f j)
    (hi : a.divergence k v b 1 - a.coarse k v b 1 ≤ disclosure k f j)
    (hj : ∀ u ∈ Icc b.ell (1-b.η₀), a.divergence k v b u - a.coarse k v b u ≤
      d.heated Q (variance k v b u true / v.g))
    (hstart : i.Y ≤ kept v f i j + x.ψ 1)
    (hstop : o.ψ₀ = x.φ b.ell + entropyShift k v f j b false + entropyShift k v f j b true)
    (he : o.highEnergy = terminalEnergy k v f j b false + terminalEnergy k v f j b true) :
    Nonempty (PathWitness k v f i j b m o) := by
  have h₁ := a.initial_bound k v f i j b m hv hE hB hi
  have h₂ := fun u hu => a.later_bound d Q k v f i j b m hv hg hr hr' hρ hd hs
    hδ hl hc hE hB hQ hQ' hw hu (hj u hu)
  exact ⟨⟨_,_,ends k v f i j b o x.ψ x.φ hstart hstop he, x.data m h₁ h₂ hv hg⟩⟩

end Six.EntranceReal
