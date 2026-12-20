import Six.SyncJoinJoint
import Six.SyncJoinResponses
import Six.SyncJoinActual
import Six.SyncJoinObserved

/-! Recombination of the two separate regressions recovers the joint
residual exactly. The same row vectors occur in the covariance
identity, the accelerated high block and the weighted square. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative Letters.ShiftLaw MMSE Real Finset Filter Sync
  SyncGradient SyncSeparation
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m)) (w : ℝ)

def joint : Field X Z :=
  Block.rows fun i => jointRow X.p Z.p (direct (s.run lam) X w)
    (opposite (s.run lam) Z w) (s.firstScale lam w) (s.oppositeHeat lam w) i

theorem joint_density :
    s.density X Z lam w =
      (∑ i, s.priceRate lam w i * ‖s.joint lam X Z w i‖^2) + gapCost X Z (s.run lam) w :=
  loss_rows X.p Z.p (direct (s.run lam) X w) (opposite (s.run lam) Z w)
    (s.firstScale lam w) (s.oppositeHeat lam w) (s.priceRate lam w) _

theorem combine (hw : w ∈ s.span) (i : Fin (n+m)) :
    s.combined lam X Z w i - (1+s.firstScale lam w i) • dx X (s.run lam) Z w i -
      (1+s.oppositeHeat lam w i) • dz X (s.run lam) Z w i = s.joint lam X Z w i := by
  let k := s.directHeat lam w
  let o := s.oppositeHeat lam w
  let h := s.firstScale lam w
  let x := normalized X k
  let z := normalized Z o
  let f := fun a => x a i
  let g := fun b => z b i
  let e := fun a => firstError X k i (h i) a
  let r := fun b => secondError Z o i b
  have he (a) : e a = datum (n+m) (f a) - (1+h i) • fit X.p x f a :=
    first_normal X k i (s.positive_direct lam hw) _ a
  have hr (b) : r b = datum (n+m) (g b) + errorNoise i - (1+o i) • fit Z.p z g b :=
    second_normal Z o i (s.positive_opposite lam hw) b
  change Block.first X.p Z.p e + Block.second X.p Z.p r -
    (1+h i) • differenceX X.p Z.p x z f - (1+o i) • differenceZ X.p Z.p x z g =
      jointRow X.p Z.p x z h o i
  apply PiLp.ext
  rintro ⟨a,b⟩
  let t := √(X.p.prob a * Z.p.prob b)
  change t • e a + t • r b -
    (1+h i) • (t • miss X.p x f a -
      t • miss (mix X.p Z.p) (sumCenters x z) (fun j => f j.1) (a,b)) -
    (1+o i) • (t • miss Z.p z g b -
      t • miss (mix X.p Z.p) (sumCenters x z) (fun j => g j.2) (a,b)) =
    t • jointError X.p Z.p x z h o i (a,b)
  rw [he,hr]
  simp only [miss,jointError,f,g]
  module

variable {s lam X Z w}
theorem posterior_of_square (p : s.Part X Z lam) (d : Field X Z) {c : Band}
    (h : s.Range lam c) (hw : w ∈ wide) (hr : s.Speeds lam w p.σ)
    (ht : (∑ i, s.priceRate lam w i * ‖s.joint lam X Z w i - d i‖^2) ≤ p.leftover w) :
    Nonempty (s.Posterior lam X Z p w d) := by
  refine ⟨⟨dx X (s.run lam) Z w, dz X (s.run lam) Z w,s.gRow lam X Z w,
    gamma_sum _ _ _ _,s.signed_correlation lam X Z w (fun i => (h.weight i).1)
      (fun i => (hr.heat i).1),s.interaction_eq lam X Z w h.early hw,
    s.turn_difference lam X Z w h.early hw,?_⟩⟩
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => congrArg (fun y => s.priceRate lam w i * ‖y‖^2) ?_)) ht
  rw [PiLp.sub_apply,← s.combine lam X Z w (Part.span_wide h.early hw) i]
  unfold firstScale
  abel

end Six.SyncJoin.Setup
