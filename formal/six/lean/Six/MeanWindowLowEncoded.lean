import Six.MeanWindowLowForm
import Six.MeanWindowLowArrange

/-! Transfer the directional estimate to the exact test matrix used
by the low part of the synchronized window. -/

noncomputable section
namespace Six.MeanWindowLow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace

open SyncJoin MeanDegrade CostLow

variable {a l p c h r : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    (A : Space c ≃ₗᵢ[ℝ] Space a) (L : Space h ≃ₗᵢ[ℝ] Space l) (g : ℝ)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Space c × Space r} {U : Ω → Space h} {v t E : ℝ}
    (J : Joined μ X U v t E) (s : Setup p r)

theorem encoded (hg : 0 ≤ g) (ha : ∀ i, 2 ≤ s.a i)
    (hz : MemLp (MeanDegrade.second e A L g s X U) 2 J.law)
    (hh : ∀ u : Space c, ∀ y : Space h,
      g * (∫ z, (⟪u,(X z.1.1).1 - z.2⟫ + ⟪y,U z.1.1 - z.1.2⟫)^2 ∂J.law) ≤
        ‖u‖^2 + ‖y‖^2)
    (b : Fin p → ℝ) :
    form (matrix J.law (MeanDegrade.second e A L g s X U) (Fin.castAdd r)) b ≤
      1/2 * ∑ i, b i^2 := by
  obtain ⟨z,hz₁,hz₂⟩ := normalized s ha b
  obtain ⟨u,y,hn,hi⟩ := tests e A L g z
  rw [form_eq hz]
  simp only [MeanDegrade.second,hz₂,diff,hi,mul_pow,sq_sqrt hg,integral_const_mul]
  exact (hh u y).trans (hn.le.trans hz₁)

end Six.MeanWindowLow
