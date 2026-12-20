import Six.SyncJoinFinite
import Six.SyncJoinObserve

/-! Passage from the estimates on a finite residual path to the
arbitrary-input comparison. Both sequences, all six statistics, the
charge for smoothing and the auxiliary label are chosen in the proof. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncComplement Filter
open scoped Topology

variable {n m l j : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) {P h κ u : ℝ}
  (A : Space (n+m) →L[ℝ] Space l) (B : Space (n+m) →L[ℝ] Space j)
  {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m))

/-- The outstanding finite estimates are on the residual path, with
no public label or transport partner to choose. The covariance bound
is imposed on the approximations with the allowed relaxed constant. -/
def ResidualEstimates (hs : ∀ i, AxisBound r (s.L i)) (P h : ℝ) : Prop :=
  ∀ (U : ℕ → Sample μ (n+m)) (V : ℕ → Sample ν (n+m)),
    Approx μ X (fun t => (U t).draw) → Approx ν Z (fun t => (V t).draw) →
    ∀ᶠ t in atTop,
      SyncGradient.CovLe (axes m) (V t).word.p (right (n := n) (m := m) (V t).word)
        Finset.univ b.K₀ ∧
      s.Projected a hs (U t).word (V t).word P
        (hot (U t).word.p.dist (A ∘ (U t).word.X) (B ∘ (U t).word.X) P h)
        (marginal (V t).word.p.dist (sndMap n m ∘ (V t).word.X) 1 1.6)

theorem approximate (hs : ∀ i, AxisBound r (s.L i))
    (hx : Measurable X) (hz : Measurable Z) (hi : MemLp X 2 μ) (hj : MemLp Z 2 ν)
    (hx₀ : ∫ ω, X ω ∂μ = 0) (hz₀ : ∫ ω, Z ω ∂ν = 0)
    (hp : 0 < P) (hh : 0 < h) (hc : κ/u^2 ≤ r.c₀/8)
    (he : s.ResidualEstimates (μ := μ) (ν := ν) a A B X Z hs P h)
    {I : ℝ} (hI : I ≤ s.start μ ν X Z + κ*s.power ν Z/u^2) :
    Nonempty (Approximation a I (s.finish μ X r.lam) P
      (hot μ (A ∘ X) (B ∘ X) P h) (s.power ν Z) (s.cov ν Z)
      (marginal ν (sndMap n m ∘ Z) 1 1.6)) := by
  obtain ⟨U,hu⟩ := quantized hx hi hx₀
  obtain ⟨V,hv⟩ := quantized hz hj hz₀
  have hw := s.finite_power hv
  have hstart := (s.finite_start hu hv r.lam).add ((hw.const_mul κ).div_const (u^2))
  have hend := s.finite_finish hu r.lam
  have hhot := finite_hot hu hi A B hh (add_pos hp hh)
  have hcov := s.finite_cov hv
  have hhigh := finite_marginal hv hj (sndMap n m) (h := 1.6) (p := 1)
    (by norm_num) (by norm_num)
  refine ⟨⟨_,_,_,_,_,_,_,hI,hstart,hend,hhot,hw,hcov,hhigh,?_⟩⟩
  filter_upwards [he U V hu hv] with t ht
  exact s.finite a hs (U t).word (V t).word hp
    (mul_nonneg zero_le_two ENNReal.toReal_nonneg) hc ht.1 ht.2

end Six.SyncJoin.Setup
