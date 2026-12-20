import Six.SyncJoinResidual
import Six.SyncJoinInstrument

/-! The projection is charged against the physical loss at every
time. Before averaging out the additional Gaussian we keep its
full projected square. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Filter Finset
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m)) (β : ℝ)
  (S : Finset (Fin (n+m)))

def original (w : ℝ) := pull X Z (s.chosen lam X Z β S w)

def Orthogonal : Prop :=
  ∀ w ∈ s.span, ∀ i ∈ S, ⟪includeRow X.I Z.I (n+m) (s.joint lam X Z w i),
    s.lifted lam X Z β w (s.testQ lam X Z β w i)⟫ =
      ‖s.lifted lam X Z β w (s.testQ lam X Z β w i)‖^2

theorem charge (hb : 0 ≤ β) (ho : s.Orthogonal lam X Z β S) (w : ℝ) (hw : w ∈ s.span) :
    (∑ i, s.priceRate lam w i * ‖s.joint lam X Z w i - s.original lam X Z β S w i‖^2) +
      s.projectedCost lam X Z β S w + gapCost X Z (s.run lam) w ≤ s.density X Z lam w := by
  rw [joint_density,← s.chosen_cost lam X Z β S w hw hb]
  refine add_le_add (pull_square X Z (s.joint lam X Z w) (s.chosen lam X Z β S w)
    (s.positive_rate lam hw) ?_) le_rfl
  intro i
  unfold chosen
  by_cases hi : i ∈ S
  · rw [s.masked_at lam X Z β S w _ hi]
    exact ho w hw i hi
  · rw [s.masked_off lam X Z β S w _ hi,inner_zero_right,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem charged (hb : 0 ≤ β) (ho : s.Orthogonal lam X Z β S) (w : ℝ) (hw : w ∈ s.span) :
    s.projectedCost lam X Z β S w + gapCost X Z (s.run lam) w ≤ s.density X Z lam w := by
  have he := s.charge lam X Z β S hb ho w hw
  rw [add_assoc] at he
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ =>
    mul_nonneg (s.positive_rate lam hw i) (sq_nonneg _))).trans he

def allocation (d : ℝ) (hb : 0 ≤ β) (ho : s.Orthogonal lam X Z β S)
    (hm : AEStronglyMeasurable (s.projectedCost lam X Z β S) (volume.restrict s.span)) :
    s.Part X Z lam where
  σ := d
  q := s.projectedCost lam X Z β S
  int := by
    refine Integrable.mono' (s.density_int X Z lam) hm
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_)
    have hn : 0 ≤ s.projectedCost lam X Z β S w :=
      s.cost_nn lam X Z β S w hw (s.testQ lam X Z β w)
    rw [Real.norm_of_nonneg hn]
    exact (le_add_of_nonneg_right (s.gapCost_pos X Z lam w)).trans
      (s.charged lam X Z β S hb ho w hw)
  nn := fun w hw => s.cost_nn lam X Z β S w hw (s.testQ lam X Z β w)
  projected := s.charged lam X Z β S hb ho

theorem original_off (hl : S ⊆ lows n m) (w : ℝ) (i) (hi : i ∈ highs n m) :
    s.original lam X Z β S w i = 0 := by
  apply pull_zero
  exact s.masked_off lam X Z β S w _ (fun h => disjoint_left.mp (split_axes n m).1 (hl h) hi)

theorem original_norm (w : ℝ) (hw : w ∈ s.span) (hb : 0 ≤ β)
    {d : ℝ} (hs : s.Speeds lam w d) :
    (∑ i ∈ S, ‖s.lifted lam X Z β w (s.testQ lam X Z β w i)‖^2) ≤
      100 * s.projectedCost lam X Z β S w := by
  have he := norm_le_weighted X Z (r := s.priceRate lam w) hs.rate (s.chosen lam X Z β S w)
  rw [s.chosen_cost lam X Z β S w hw hb,PiLp.norm_sq_eq_of_L2] at he
  refine le_trans ?_ he
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => sq_nonneg _))
  exact le_of_eq (sum_congr rfl fun i hi => by rw [chosen,s.masked_at lam X Z β S w _ hi])

end Six.SyncJoin.Setup
