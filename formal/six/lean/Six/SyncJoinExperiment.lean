import Six.SyncJoinLocal
import Six.SyncJoinGain
import Six.SyncJoinReduced

/-! Transport the local posterior calculation and the weighted score
test to the original residual-estimate interface. No selection of
auxiliary words, projected energies or separate scalar profiles is
required outside the construction. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set Filter

/-- The extra independent Gaussian used in the score and displacement
tests is retained when computing their squared norms. -/
abbrev Augmented {k : ℕ} (X Z : Word k) :=
  Block (Fin k) (Block (X.I × Z.I) (Lp ℝ 2
    ((stdGaussian (Space k)).prod (stdGaussian (Space k)))))

variable {n m k j : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) (hs : ∀ i, AxisBound r (s.L i))
  (X Z : Word (n+m)) (p : s.Part X Z r.lam) (c : Band)
local notation "d₁" => s.stats hs X Z (p.portion hs)

/-- Weighted projection on the gain window. All tests are on a
common finite product of the actual two alphabets and noises. -/
structure Gain (P H : ℝ) where
  I : Set ℝ
  g : ℝ → ℝ
  C : ℝ
  Y : ℝ → Augmented X Z
  D : ℝ → Augmented X Z
  interval : MeasurableSet I
  contained : I ⊆ s.span
  int : IntegrableOn g I
  window : 1-ε/4 ≤ ∫ w in I, g w
  measurable : IntegrableOn (fun w => ‖D w‖^2) I
  split : ∀ w ∈ I, ‖Y w-D w‖^2 ≤ p.q w
  score : ∀ w ∈ I, g w/P * (H-C*((d₁).E+(d₁).W)) ≤ ‖Y w‖^2
  probe : (∫ w in I, ‖D w‖^2) ≤ a.δ'^2/2 * ((d₁).E+(d₁).W)
  reference : (1-a.δ')*((∫ w in I, g w)/P)*C ≤ a.δ'/2

variable {s a hs X Z p c} {P H : ℝ}

theorem separate_of_gain (h : s.Range r.lam c)
    (g : Geometry (n := n) (m := m) (principal n m Z) c)
    (e : s.Local a hs X Z p c) (u : s.Gain a hs X Z p P H) :
    Nonempty (s.Separate a hs X Z (p.portion hs) c P H) := by
  refine e.separate h g u.window ?_
  exact projected_density a u.Y u.D u.interval measurableSet_Ioi u.contained
    p.int p.nn u.int u.measurable (add_nonneg (d₁).hE (d₁).hW) u.split u.score u.probe u.reference

def Tested (s : Setup n m) (a : Accuracy r ε) (hs : ∀ i, AxisBound r (s.L i))
    (X Z : Word (n+m)) (c : Band) (P H : ℝ) : Prop :=
  ∃ p : s.Part X Z r.lam, Nonempty (s.Local a hs X Z p c) ∧ Nonempty (s.Gain a hs X Z p P H)

section
variable (s : Setup n m) (a : Accuracy r ε) (hs : ∀ i, AxisBound r (s.L i))
  {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}
  (A : Space (n+m) →L[ℝ] Space k) (B : Space (n+m) →L[ℝ] Space j)
  (source : Ω → Space (n+m)) (partner : Ξ → Space (n+m)) {h : ℝ}

theorem tested (w : Window n m ν partner b c) (hclock : s.Range r.lam c)
    (ht : ∀ (U : ℕ → Sample μ (n+m)) (V : ℕ → Sample ν (n+m)),
      Approx μ source (fun t => (U t).draw) → Approx ν partner (fun t => (V t).draw) →
      ∀ᶠ t in atTop, ∀ (α : Type) [Fintype α] (l : Label.Split (V t).word.p α),
        Fintype.card α ≤ Fintype.card (V t).word.I+1 →
        SyncLabel.Bounds s.L (V t).word l a.K →
        s.Tested a hs (U t).word (SyncLabel.residual s.L (V t).word l) c P
          (hot (U t).word.p.dist (A ∘ (U t).word.X) (B ∘ (U t).word.X) P h)) :
    s.ResidualEstimates (μ := μ) (ν := ν) a A B source partner hs P h := by
  refine s.reduced a hs source A B w hclock ?_
  intro U V hu hv
  filter_upwards [s.finite_geometry w hv, ht U V hu hv] with t hg he
  intro α _ l hα hl
  obtain ⟨p,⟨e⟩,⟨u⟩⟩ := he α l hα hl
  exact ⟨p.portion hs,separate_of_gain hclock (hg.2 α l) e u⟩

end
end Six.SyncJoin.Setup
