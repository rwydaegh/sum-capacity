import Six.SyncJoinScalar
import Six.SyncJoinCharge
import Six.SyncJoinChoices
import Six.SyncProbeMeasurable

/-! The projected energy, paired test and two weighted costs all use
the same physical experiment. Only scalar observations of these
fields need to be measurable. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Filter
open scoped RealInnerProductSpace

variable {n m : ℕ} {s : Setup n m} {b : Base} {r : Margin b}
  {ε : ℝ} {a : Accuracy r ε} {S : Finset (Fin (n+m))}
  {P β δ A M C σ : ℝ} {I : Set ℝ} {g : ℝ → ℝ}
  (h : s.Bounds a S P β δ A M C I g σ) (X Z : Word (n+m))
  (d : ℝ) (ho : s.Orthogonal r.lam X Z β S)

def Bounds.paid : s.Part X Z r.lam :=
  s.allocation r.lam X Z β S d h.positive.le ho
    (s.projectedCost_meas r.lam X Z β S h.positive)

theorem Bounds.paid_scalar {c : Band} (hr : s.Range r.lam c)
    (rates : ∀ w ∈ wide, s.Speeds r.lam w d)
    (hi : ∀ w ∈ J,
      ⟪s.innovation r.lam X Z w,s.original r.lam X Z β S w⟫ ≤
        √(a.δ*(SyncLabel.power s.L Z + highLoss n m Z)/6*(100*s.projectedCost r.lam X Z β S w))) :
    s.ScalarControl a X Z (h.paid X Z d ho) := by
  intro w hw
  refine ⟨s.original r.lam X Z β S w,?_,s.original_off r.lam X Z β S h.low w,hi w⟩
  have hw' := h.inside (h.covers hw)
  refine posterior_of_square (h.paid X Z d ho) _ hr hw (rates w hw) ?_
  have hu := s.charge r.lam X Z β S h.positive.le ho w hw'
  exact le_sub_iff_add_le.mpr ((le_add_of_nonneg_right (s.gapCost_pos X Z r.lam w)).trans hu)

def Bounds.paid_gain (hs : ∀ i, AxisBound r (s.L i)) {H : ℝ}
    (hi : IntegrableOn (s.predictionCost r.lam X Z β S) I)
    (ht : (∫ w in I, s.predictionCost r.lam X Z β S w) ≤
      a.δ'^2/2*(SyncLabel.power s.L Z + highLoss n m Z))
    (hy : ∀ w ∈ I, g w/P * (H-C*(SyncLabel.power s.L Z + highLoss n m Z)) ≤
      s.scoreCost r.lam X Z β S w) :
    s.Gain a hs X Z (h.paid X Z d ho) P H := by
  have he : (fun w => ‖s.predictRows r.lam X Z β S w‖^2) =ᵐ[volume.restrict I]
      s.predictionCost r.lam X Z β S :=
    ae_restrict_of_forall_mem h.interval fun w hw =>
      s.predict_cost r.lam X Z β S w (h.inside hw) h.positive.le
  refine ⟨I,g,C,s.scoreRows r.lam X Z β S,s.predictRows r.lam X Z β S,h.interval,h.inside,
    h.integrable,h.window,(integrableOn_congr_fun_ae he).mpr hi,?_,?_,?_,h.reference⟩
  · intro w hw
    exact (s.split_cost r.lam X Z β S w (h.inside hw) h.positive.le).le
  · intro w hw
    exact (hy w hw).trans_eq (s.score_cost r.lam X Z β S w (h.inside hw) h.positive.le).symm
  · exact (integral_congr_ae he).trans_le ht

end Six.SyncJoin.Setup
