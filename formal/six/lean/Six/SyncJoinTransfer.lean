import Six.SyncJoinTest
import Six.SyncJoinAverage
import Six.SyncJoinResponses
import Six.SyncProjectTest

/-! Pair the innovation with a scalar test of the heated experiment.
The separate posterior estimate and the true input have the same
pairing. Only the averaged estimate retains dependence on the old
Gaussian noise. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.ShiftLaw MMSE Real Finset Filter Sync
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m)) (β w : ℝ)
  (g : Space (n+m) → ℝ)
local notation "γ" => stdGaussian (Space (n+m))
local notation "γ₂" => Measure.prod (stdGaussian (Space (n+m))) (stdGaussian (Space (n+m)))
local notation "U" => s.pairInput lam X Z w
local notation "K" => s.directHeat lam w
local notation "V" => s.standardized lam X Z β w
local notation "P" => mix X.p Z.p
local notation "x₀" => direct (s.run lam) X w
local notation "z₀" => opposite (s.run lam) Z w
local notation "O" => s.oppositeHeat lam w
local notation "G" => s.lifted lam X Z β w g

def testPair (f : Z.I → Noise (n+m)) :=
  ∑ j, (P).prob j * ⟪includeNoise (n+m) (f j.2),s.probeEntry lam X Z β w g j⟫

def avgRow (i : Fin (n+m)) :=
  averaged Z.p z₀ (fun b => z₀ b i)

theorem testPair_eq (f : Z.I → Noise (n+m)) :
    ⟪includeRow X.I Z.I (n+m) (Block.second X.p Z.p f),G⟫ =
      s.testPair lam X Z β w g f := by
  rw [includeRow,Block.second,expand_tensor,lifted,doubleRow,Block.tensor_inner,
    testPair,Fintype.sum_prod_type]
  simp only [mix,mul_sum,mul_assoc]

theorem testPair_integral (hw : w ∈ s.span) (hb : 0 ≤ β) (hg : s.testable lam X Z β w g)
    (f : Z.I → Noise (n+m)) (F : Z.I → Space (n+m) → ℝ)
    (hf : ∀ b, ⇑(f b) =ᵐ[γ] F b) :
    s.testPair lam X Z β w g f = ∑ j, (P).prob j * ∫ z,
      F j.2 z.1 * g (SyncProject.sample U K β j z) ∂γ₂ :=
  sum_congr rfl fun j _ => congrArg ((P).prob j * ·)
    (double_inner (includeNoise_ae _ (hf j.2)) (s.entry_ae lam X Z β w g hw hb hg j))

theorem testPair_datum (hw : w ∈ s.span) (hb : 0 ≤ β) (hg : s.testable lam X Z β w g)
    (i : Fin (n+m)) :
    s.testPair lam X Z β w g (fun b => datum (n+m) (z₀ b i)) =
      ⟪s.lifted lam X Z β w (s.predict lam X Z β w i),G⟫ := by
  rw [s.testPair_integral lam X Z β w g hw hb hg _ (fun b _ => z₀ b i)
    (fun b => datum_ae _ _),
    s.lifted_pair lam X Z β w _ _ hw hb (s.predict_lp lam X Z β w i) hg]
  refine Eq.trans ?_ (SyncProject.transfer P V (fun j => z₀ j.2 i) g hg).symm
  refine sum_congr rfl fun j _ => congrArg ((P).prob j * ·) ?_
  rw [integral_const_mul,integral_const_mul]
  exact congrArg (z₀ j.2 i * ·) (SyncProject.sample_integral U K β
    (s.positive_direct lam hw) hb j g (hg j).aestronglyMeasurable)

theorem testPair_fit (hw : w ∈ s.span) (hb : 0 ≤ β) (hg : s.testable lam X Z β w g)
    (i : Fin (n+m)) :
    s.testPair lam X Z β w g (fit Z.p z₀ (fun b => z₀ b i)) =
      ⟪s.lifted lam X Z β w (s.predict lam X Z β w i),G⟫ := by
  let f := fun b => z₀ b i
  rw [s.testPair_integral lam X Z β w g hw hb hg _ (fun b r => estimate Z.p z₀ f (z₀ b+r))
    (fit_ae Z.p z₀ f),s.lifted_pair lam X Z β w _ _ hw hb (s.predict_lp lam X Z β w i) hg]
  exact SyncProject.opposite_projection X.p Z.p K β (s.positive_direct lam hw) hb x₀ z₀ f g hg

theorem testPair_center (hw : w ∈ s.span) (hb : 0 ≤ β) (hg : s.testable lam X Z β w g)
    (i : Fin (n+m)) :
    ⟪includeRow X.I Z.I (n+m) (s.innovation lam X Z w i),G⟫ =
      -(O i) * ⟪s.lifted lam X Z β w (s.predict lam X Z β w i),G⟫ +
      (1+O i) * s.testPair lam X Z β w g (fun _ => s.avgRow lam Z w i) := by
  let y := secondError Z O i
  let f := fun b => z₀ b i
  let d := fun b => datum (n+m) (f b)
  let r := fit Z.p z₀ f
  let a := s.avgRow lam Z w i
  let t := 1+O i
  let L := s.testPair lam X Z β w g
  have he (b) : y b - Block.mean Z.p y = d b - t • r b + t • a :=
    centered_response Z.p z₀ f (normalized_centered Z O i) (errorNoise i)
      (O i) y (second_normal Z O i (s.positive_opposite lam hw)) b
  have hL : L (fun b => y b - Block.mean Z.p y) =
      L d - t * L r + t * L (fun _ => a) := by
    simp only [L,testPair,he,map_add,map_sub,map_smul,inner_add_left,inner_sub_left,
      real_inner_smul_left,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      mul_left_comm ((P).prob _) t,← mul_sum]
  change ⟪includeRow X.I Z.I (n+m) (Block.second X.p Z.p
    (fun b => y b - Block.mean Z.p y)),G⟫ = _
  rw [testPair_eq]
  refine hL.trans ?_
  have hd : L d = _ := s.testPair_datum lam X Z β w g hw hb hg i
  have hr : L r = _ := s.testPair_fit lam X Z β w g hw hb hg i
  rw [hd,hr]
  unfold t L a
  ring

end Six.SyncJoin.Setup
