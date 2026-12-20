import Six.SyncJoinAdjoint
import Six.SyncJoinTest

/-! Mask a test by the selected low coordinates. Its squared norm
after multiplying by the square root of the clock rate is precisely
the cost used in the gain comparison. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.ShiftLaw MMSE Real Finset Filter Sync
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m)) (β : ℝ)
  (S : Finset (Fin (n+m))) (w : ℝ)
  (f : Fin (n+m) → Space (n+m) → ℝ)

def masked : Augmented X Z :=
  Block.rows fun i => if i ∈ S then s.lifted lam X Z β w (f i) else 0

def priced : Augmented X Z :=
  Block.rows fun i => √(s.priceRate lam w i) • s.masked lam X Z β S w f i

theorem masked_at {i} (hi : i ∈ S) :
    s.masked lam X Z β S w f i = s.lifted lam X Z β w (f i) := ite_eq_left hi

theorem masked_off {i} (hi : i ∉ S) : s.masked lam X Z β S w f i = 0 := ite_eq_right hi

theorem masked_sq (r : Fin (n+m) → ℝ) :
    weighted X Z r (s.masked lam X Z β S w f) =
      ∑ i ∈ S, r i * ‖s.lifted lam X Z β w (f i)‖^2 := by
  rw [weighted,← sum_subset (subset_univ S)
    (f := fun i => r i * ‖s.masked lam X Z β S w f i‖^2)]
  · exact sum_congr rfl fun i hi => by rw [masked_at _ _ _ _ _ _ _ _ hi]
  · intro i _ hi
    rw [masked_off _ _ _ _ _ _ _ _ hi,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]

theorem masked_pair (x : Augmented X Z) :
    ⟪x,s.masked lam X Z β S w f⟫ =
      ∑ i ∈ S, ⟪x i,s.lifted lam X Z β w (f i)⟫ := by
  rw [PiLp.inner_apply,← sum_subset (subset_univ S)
    (f := fun i => ⟪x i,s.masked lam X Z β S w f i⟫)]
  · exact sum_congr rfl fun i hi => by rw [masked_at _ _ _ _ _ _ _ _ hi]
  · intro i _ hi
    rw [masked_off _ _ _ _ _ _ _ _ hi,inner_zero_right]

theorem measured_cost (hw : w ∈ s.span) (hb : 0 ≤ β)
    (hf : ∀ i, s.testable lam X Z β w (f i)) :
    weighted X Z (s.priceRate lam w) (s.masked lam X Z β S w f) =
      s.atCost lam X Z β S w f := by
  rw [masked_sq,atCost]
  exact sum_congr rfl fun i _ =>
    congrArg (s.priceRate lam w i * ·) (s.lifted_norm lam X Z β w (f i) hw hb (hf i))

theorem priced_norm (hw : w ∈ s.span) (hb : 0 ≤ β)
    (hf : ∀ i, s.testable lam X Z β w (f i)) :
    ‖s.priced lam X Z β S w f‖^2 = s.atCost lam X Z β S w f := by
  rw [← s.measured_cost lam X Z β S w f hw hb hf,priced,Block.rows_energy,weighted]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (s.positive_rate lam hw i)]

def chosen := s.masked lam X Z β S w (s.testQ lam X Z β w)

def scoreRows := s.priced lam X Z β S w (s.testY lam X Z β w)

def predictRows := s.priced lam X Z β S w (s.testD lam X Z β w)

theorem chosen_cost (hw : w ∈ s.span) (hb : 0 ≤ β) :
    weighted X Z (s.priceRate lam w) (s.chosen lam X Z β S w) =
      s.projectedCost lam X Z β S w :=
  s.measured_cost lam X Z β S w _ hw hb (s.testQ_lp lam X Z β w)

theorem score_cost (hw : w ∈ s.span) (hb : 0 ≤ β) :
    ‖s.scoreRows lam X Z β S w‖^2 = s.scoreCost lam X Z β S w :=
  s.priced_norm lam X Z β S w _ hw hb (s.testY_lp lam X Z β w)

theorem predict_cost (hw : w ∈ s.span) (hb : 0 ≤ β) :
    ‖s.predictRows lam X Z β S w‖^2 = s.predictionCost lam X Z β S w :=
  s.priced_norm lam X Z β S w _ hw hb (s.testD_lp lam X Z β w)

theorem split_cost (hw : w ∈ s.span) (hb : 0 ≤ β) :
    ‖s.scoreRows lam X Z β S w - s.predictRows lam X Z β S w‖^2 =
      s.projectedCost lam X Z β S w := by
  have he : s.scoreRows lam X Z β S w - s.predictRows lam X Z β S w =
      s.priced lam X Z β S w (s.testQ lam X Z β w) := by
    apply PiLp.ext
    intro i
    let r := √(s.priceRate lam w i)
    let L := s.masked lam X Z β S w
    change r • L (s.testY lam X Z β w) i - r • L (s.testD lam X Z β w) i =
      r • L (s.testQ lam X Z β w) i
    rw [← smul_sub]
    unfold L
    by_cases hi : i ∈ S
    · simp only [s.masked_at lam X Z β S w _ hi,s.lifted_split lam X Z β w hw hb]
    · simp only [s.masked_off lam X Z β S w _ hi,sub_zero]
  rw [he,s.priced_norm lam X Z β S w _ hw hb (s.testQ_lp lam X Z β w)]
  rfl

end Six.SyncJoin.Setup
