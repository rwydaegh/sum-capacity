import Six.SyncJoinProfile
import Six.SyncJoinWindows
import Six.SyncJoinGeometry

/-! A covariance window on the original law suffices for every
approximating word and every residual label. There is no diagonal
covariance or positive lower eigenvalue hypothesis on the low block. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Finset Filter

variable {n m k j : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) (hs : ∀ i, AxisBound r (s.L i))
  {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}
  (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m))

structure Window (n m : ℕ) (ν : Measure Ξ) (Z : Ξ → Space (n+m)) (b : Base) (c : Band) where
  ρ : ℝ
  ρ₀ : ℝ
  K : ℝ
  hρ : ρ < c.ρ
  hρ₀ : c.ρ₀ < ρ₀
  hK : K < b.K₀
  hM : K < c.M
  low : ∀ u, form (matrix ν Z (Fin.castAdd m)) u ≤ ρ * ∑ i, u i^2
  high : ∀ u, form (highMatrix (n := n) (m := m) ν Z) u ≤ K * ∑ i, u i^2
  lower : ∀ u, ρ₀ * ∑ i, u i^2 ≤ form (highMatrix (n := n) (m := m) ν Z) u

variable {Z} {c : Band}

theorem finite_geometry {V : ℕ → Sample ν (n+m)} (w : Window n m ν Z b c)
    (hz : Approx ν Z (fun t => (V t).draw)) :
    ∀ᶠ t in atTop,
      CovLe (axes m) (V t).word.p (right (n := n) (m := m) (V t).word) univ b.K₀ ∧
      ∀ (α : Type) [Fintype α] (l : Label.Split (V t).word.p α),
        Geometry (n := n) (m := m) (principal n m (SyncLabel.residual s.L (V t).word l)) c := by
  filter_upwards [cov_window hz w.hK w.high, upper_window (Fin.castAdd m) hz w.hρ w.low,
    upper_window (Fin.natAdd n) hz w.hM w.high,
    lower_window (Fin.natAdd n) hz w.hρ₀ w.lower] with t hk hl hh hd
  refine ⟨hk, ?_⟩
  intro α _ l
  let R := SyncLabel.residual s.L (V t).word l
  let O := rotation n m R
  let Y := principal n m R
  have he (v : Space m) : highForm n m Y v =
      ∑ i, (V t).word.p.prob i * (∑ j, (O.symm v) j * (V t).word.X i (Fin.natAdd n j))^2 := by
    refine (high_form_rotate R O v).trans ?_
    exact (s.high_form_label (V t).word l (O.symm v)).trans (high_coord_form _ _)
  have hn (v : Space m) : ‖v‖^2 = ∑ j, (O.symm v) j ^ 2 := by
    rw [← norm_sq_coord, O.symm.norm_map]
  refine ⟨low_cov Y ?_, high_cov Y ?_, high_lower Y ?_, principal_diag R⟩
  · intro u
    exact (low_form_rotate R O u).trans_le ((s.low_form_label (V t).word l u).trans (hl u))
  · intro v
    rw [he, hn]
    exact hh (fun j => (O.symm v) j)
  · intro v
    rw [he, hn]
    exact hd (fun j => (O.symm v) j)

variable (A : Space (n+m) →L[ℝ] Space k) (B : Space (n+m) →L[ℝ] Space j)
  {P h : ℝ}

/-- The remaining estimates need only hold after centering within
the admissible auxiliary classes. The two test profiles, covariances,
marginal loss and both convergence arguments are fixed by the laws. -/
theorem reduced (w : Window n m ν Z b c) (hclock : s.Range r.lam c)
    (hsep : ∀ (U : ℕ → Sample μ (n+m)) (V : ℕ → Sample ν (n+m)),
      Approx μ X (fun t => (U t).draw) → Approx ν Z (fun t => (V t).draw) →
      ∀ᶠ t in atTop, ∀ (α : Type) [Fintype α] (l : Label.Split (V t).word.p α),
        Fintype.card α ≤ Fintype.card (V t).word.I+1 →
        SyncLabel.Bounds s.L (V t).word l a.K →
        let Y := SyncLabel.residual s.L (V t).word l
        ∃ p : s.Portion hs (U t).word Y, Nonempty (s.Separate a hs (U t).word Y p c P
          (hot (U t).word.p.dist (A ∘ (U t).word.X) (B ∘ (U t).word.X) P h))) :
    s.ResidualEstimates (μ := μ) (ν := ν) a A B X Z hs P h := by
  intro U V hu hv
  filter_upwards [s.finite_geometry w hv,hsep U V hu hv] with t hg he
  refine ⟨hg.1, ?_⟩
  intro α _ l hα hl
  obtain ⟨p,⟨hp⟩⟩ := he α l hα hl
  have ho := s.projection a hs (U t).word (SyncLabel.residual s.L (V t).word l) p
    hclock (hg.2 α l) hp
  rw [label_marginal] at ho
  exact ho

end Six.SyncJoin.Setup
