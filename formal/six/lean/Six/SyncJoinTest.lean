import Six.SyncJoinLift
import Six.SyncJoinObserved
import Six.SyncProjectNoise
import Six.SyncProjectAlgebra

/-! Realize a scalar statistic of the heated experiment on both
independent Gaussian noises. In the weighted inner product both
the labels and the letters keep their original probabilities. -/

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

def testable : Prop := ∀ j, MemLp (fun z => g (V j + z)) 2 γ

def probeEntry (j : X.I × Z.I) : DoubleNoise (n+m) := by
  classical
  let f := fun z => g (SyncProject.sample U K β j z)
  exact if h : MemLp f 2 γ₂ then h.toLp f else 0

def lifted := doubleRow X.p Z.p (s.probeEntry lam X Z β w g)

theorem entry_ae (hw : w ∈ s.span) (hb : 0 ≤ β) (hg : s.testable lam X Z β w g) (j) :
    ⇑(s.probeEntry lam X Z β w g j) =ᵐ[γ₂] fun z => g (SyncProject.sample U K β j z) := by
  have he := SyncProject.sample_lp U K β (s.positive_direct lam hw) hb j (g := g) (hg j)
  unfold probeEntry
  dsimp only
  rw [dite_eq_left he]
  exact he.coeFn_toLp

theorem lifted_pair (h : Space (n+m) → ℝ) (hw : w ∈ s.span) (hb : 0 ≤ β)
    (hg : s.testable lam X Z β w g) (hh : s.testable lam X Z β w h) :
    ⟪s.lifted lam X Z β w g,s.lifted lam X Z β w h⟫ =
      ∑ j, (P).prob j * ∫ z, g (V j+z) * h (V j+z) ∂γ := by
  rw [lifted,lifted,double_pair _ _ _ _ (s.entry_ae lam X Z β w g hw hb hg)
    (s.entry_ae lam X Z β w h hw hb hh)]
  exact sum_congr rfl fun j _ => congrArg ((P).prob j * ·)
    (SyncProject.sample_integral U K β (s.positive_direct lam hw) hb j
      (fun z => g z * h z) ((hg j).integrable_mul (hh j)).aestronglyMeasurable)

theorem lifted_norm (hw : w ∈ s.span) (hb : 0 ≤ β) (hg : s.testable lam X Z β w g) :
    ‖s.lifted lam X Z β w g‖^2 = ∑ j, (P).prob j * ∫ z, (g (V j+z))^2 ∂γ := by
  rw [← real_inner_self_eq_norm_sq,s.lifted_pair lam X Z β w g g hw hb hg hg]
  simp only [sq]

theorem testQ_lp (i : Fin (n+m)) : s.testable lam X Z β w (s.testQ lam X Z β w i) :=
  SyncProject.Q_memLp P U (s.secondInput lam X Z w) K β i (s.firstScale lam w i)
    (s.oppositeHeat lam w i)

def predict (i : Fin (n+m)) :=
  SyncProject.posterior P U (s.secondInput lam X Z w) K β i

theorem predict_lp (i : Fin (n+m)) : s.testable lam X Z β w (s.predict lam X Z β w i) :=
  estimate_lp P V (fun j => s.secondInput lam X Z w j i)

theorem testD_lp (i : Fin (n+m)) : s.testable lam X Z β w (s.testD lam X Z β w i) :=
  fun j => (s.predict_lp lam X Z β w i j).const_smul
    (s.oppositeHeat lam w i - s.firstScale lam w i)

theorem testY_lp (i : Fin (n+m)) : s.testable lam X Z β w (s.testY lam X Z β w i) := by
  intro j
  have h := (s.testQ_lp lam X Z β w i j).add (s.testD_lp lam X Z β w i j)
  simpa only [Pi.add_def,test_split,sub_add_cancel] using h

theorem lifted_split (hw : w ∈ s.span) (hb : 0 ≤ β) (i : Fin (n+m)) :
    s.lifted lam X Z β w (s.testY lam X Z β w i) -
      s.lifted lam X Z β w (s.testD lam X Z β w i) =
      s.lifted lam X Z β w (s.testQ lam X Z β w i) := by
  let y := s.testY lam X Z β w i
  let d := s.testD lam X Z β w i
  let q := s.testQ lam X Z β w i
  let E := s.probeEntry lam X Z β w
  have he (j) : E y j - E d j = E q j := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (E y j) (E d j),
      s.entry_ae lam X Z β w y hw hb (s.testY_lp lam X Z β w i) j,
      s.entry_ae lam X Z β w d hw hb (s.testD_lp lam X Z β w i) j,
      s.entry_ae lam X Z β w q hw hb (s.testQ_lp lam X Z β w i) j] with z h h₁ h₂ h₃
    exact h.trans ((congrArg₂ (· - ·) h₁ h₂).trans h₃.symm)
  apply PiLp.ext
  intro j
  let t := √(X.p.prob j.1 * Z.p.prob j.2)
  change t • E y j - t • E d j = t • E q j
  rw [← smul_sub,he]

end Six.SyncJoin.Setup
