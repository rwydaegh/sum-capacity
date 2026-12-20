import Six.SyncJoinDensity
import Six.SyncProjectBase

/-! The projected score and displacement costs on the standardized
second reading. Their definitions use one standard Gaussian after
the two independent noises have been combined. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative SyncProject Real Sync Finset

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m))

def firstScale (w : ℝ) (i : Fin (n+m)) := (s.run lam i).h w
def priceRate (w : ℝ) (i : Fin (n+m)) := (s.run lam i).rate w

theorem positive_direct {w : ℝ} (hw : w ∈ s.span) (i) :
    0 < s.directHeat lam w i := by
  let c := full s.hd s.hdq lam s.L i
  have he := (c.finite w).k_pos w ⟨(Set.mem_Ioi.mp hw).le,le_rfl⟩
  rw [c.same_k] at he
  rw [directHeat,run,FullClock.same_k]
  exact he

theorem positive_opposite {w : ℝ} (hw : w ∈ s.span) (i) :
    0 < s.oppositeHeat lam w i := by
  let c := full s.hd s.hdq lam s.L i
  have he := (c.finite w).s_pos w ⟨(Set.mem_Ioi.mp hw).le,le_rfl⟩
  rw [c.same_s] at he
  rw [oppositeHeat,run,FullClock.same_s]
  exact he

theorem positive_rate {w : ℝ} (hw : w ∈ s.span) (i) :
    0 ≤ s.priceRate lam w i := by
  let c := full s.hd s.hdq lam s.L i
  have he := (c.finite w).rate_nonneg w ⟨(Set.mem_Ioi.mp hw).le,le_rfl⟩
  rw [c.same_rate] at he
  rw [priceRate,run,FullClock.same_rate]
  exact he

def pairInput (w : ℝ) := reading (s.run lam) X Z w

def secondInput (w : ℝ) (j : X.I × Z.I) := opposite (s.run lam) Z w j.2

variable (β : ℝ)
local notation "P" => ShiftLaw.mix X.p Z.p
local notation "γ" => stdGaussian (Space (n+m))

def standardized (w : ℝ) := SyncProject.star (s.pairInput lam X Z w) (s.directHeat lam w) β

def testQ (w : ℝ) (i : Fin (n+m)) :=
  SyncProject.Q P (s.pairInput lam X Z w) (s.secondInput lam X Z w)
    (s.directHeat lam w) β i (s.firstScale lam w i) (s.oppositeHeat lam w i)

def testD (w : ℝ) (i : Fin (n+m)) (y : Space (n+m)) :=
  (s.oppositeHeat lam w i - s.firstScale lam w i) *
    SyncProject.posterior P (s.pairInput lam X Z w) (s.secondInput lam X Z w)
      (s.directHeat lam w) β i y

def testY (w : ℝ) (i : Fin (n+m)) (y : Space (n+m)) :=
  let u := s.pairInput lam X Z w
  let k := s.directHeat lam w
  let h := s.firstScale lam w i
  let t := SyncProject.score P u k β i y
  (1+h) * √(k i) * t - h * (actual k β i y - β*t) / √(k i)

theorem test_split (w : ℝ) (i : Fin (n+m)) (y : Space (n+m)) :
    s.testQ lam X Z β w i y = s.testY lam X Z β w i y - s.testD lam X Z β w i y := rfl

variable (S : Finset (Fin (n+m)))

def atCost (w : ℝ) (f : Fin (n+m) → Space (n+m) → ℝ) :=
  ∑ i ∈ S, s.priceRate lam w i * ∑ j, (P).prob j *
    ∫ z, (f i (s.standardized lam X Z β w j + z))^2 ∂γ

def projectedCost (w : ℝ) :=
  s.atCost lam X Z β S w (s.testQ lam X Z β w)

def scoreCost (w : ℝ) :=
  s.atCost lam X Z β S w (s.testY lam X Z β w)

def predictionCost (w : ℝ) :=
  s.atCost lam X Z β S w (s.testD lam X Z β w)

theorem cost_nn (w : ℝ) (hw : w ∈ s.span) (f : Fin (n+m) → Space (n+m) → ℝ) :
    0 ≤ s.atCost lam X Z β S w f := by
  unfold atCost
  exact sum_nonneg fun i _ => mul_nonneg (s.positive_rate lam hw i)
    (sum_nonneg fun j _ => mul_nonneg ((P).nonneg j) (integral_nonneg fun _ => sq_nonneg _))

end Six.SyncJoin.Setup
