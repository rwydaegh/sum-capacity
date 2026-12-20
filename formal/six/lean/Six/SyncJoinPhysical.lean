import Six.SyncJoinInnovation
import Six.SyncJoinMetrics
import Six.SyncProjectLift
import Six.SyncProbeObserved
import Six.SyncHot

/-! Synchronization from the covariance window, clock bounds and the
known reordering of the two hot projections. All residual comparisons
are made on the actual finite approximations and disclosure labels. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Filter
open scoped RealInnerProductSpace

variable {n m k j : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) (hs : ∀ i, AxisBound r (s.L i))
  {S : Finset (Fin (n+m))} {P β δ R M C σ : ℝ} {I : Set ℝ} {g : ℝ → ℝ}
  {c : Band}

local notation "Y₀" => FrameLabel.project (axes (n+m)) S
local notation "Y₁" => FrameLabel.project (axes (n+m)) Sᶜ

theorem finite_physical (X Z : Word (n+m)) (hclock : s.Range r.lam c) (cap : Caps b c)
    (d : ℝ) (hd : 4*b.F*d^2 ≤ 1) (hspeed : ∀ w ∈ wide, s.Speeds r.lam w d)
    (bound : s.Bounds a S P β δ R M C I g σ)
    (hg : Geometry (n := n) (m := m) (principal n m Z) c)
    (hm : ∀ u, (∑ i, Z.p.prob i * exp ⟪u,SyncLabel.displacement s.L Z i⟫) ≤
      exp (a.K*‖u‖^2/2)) :
    ∃ p : s.Portion hs X Z, Nonempty (s.Separate a hs X Z p c P
      (hot X.p.dist (Y₀ ∘ X.X) (Y₁ ∘ X.X) P (3*β))) := by
  have ho : s.Orthogonal r.lam X Z β S :=
    fun w hw i _ => s.joint_lifted r.lam X Z β w hw bound.positive.le i
  let p := bound.paid X Z d ho
  have hz : s.ScalarControl a X Z p := by
    refine bound.paid_scalar X Z d ho hclock hspeed ?_
    intro w hw
    have hu := hspeed w (J_wide hw)
    exact innovation_chosen bound X Z hw hu (SyncProbe.innovation_cost s X Z bound hm hw hu)
  have hy : s.Gain a hs X Z p P (hot X.p.dist (Y₀ ∘ X.X) (Y₁ ∘ X.X) P (3*β)) :=
    bound.paid_gain X Z d ho hs (SyncProbe.prediction_integrable s X Z bound hm)
      (SyncProbe.prediction_total s X Z bound hm)
      (fun _ hw => bound.score X Z hw)
  exact ⟨p.portion hs,scalar_separate hs hclock cap hg hd hspeed hz hy⟩

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}
    (X : Ω → Space (n+m)) {Z : Ξ → Space (n+m)}
    (A : Space (n+m) →L[ℝ] Space k) (B : Space (n+m) →L[ℝ] Space j)

theorem physical (hw : Window n m ν Z b c)
    (hclock : s.Range r.lam c) (cap : Caps b c)
    (d : ℝ) (hd : 4*b.F*d^2 ≤ 1) (hspeed : ∀ w ∈ wide, s.Speeds r.lam w d)
    (bound : s.Bounds a S P β δ R M C I g σ)
    (hotEq : ∀ Y : Word (n+m),
      hot Y.p.dist (A ∘ Y.X) (B ∘ Y.X) P (3*β) = hot Y.p.dist (Y₀ ∘ Y.X) (Y₁ ∘ Y.X) P (3*β)) :
    s.ResidualEstimates (μ := μ) (ν := ν) a A B X Z hs P (3*β) := by
  refine s.reduced a hs X A B hw hclock ?_
  intro U V _ hv
  filter_upwards [s.finite_geometry hw hv] with t ht
  intro α _ l _ hl
  dsimp only
  rw [hotEq]
  exact s.finite_physical a hs (U t).word (SyncLabel.residual s.L (V t).word l)
    hclock cap d hd hspeed bound (ht.2 α l) hl.mgf

end Six.SyncJoin.Setup
