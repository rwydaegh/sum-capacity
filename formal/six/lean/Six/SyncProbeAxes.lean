import Six.SyncJoinProfile
import Six.SyncJoinInvariance

/-! Standardize the heated readings of the synchronization clocks.
The high clock is common to all high coordinates. The remaining
coordinates have total power of order one over the probe variance. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

open SyncJoin Sync FineDiagonal FineRotation

theorem signal_sq {C k s a β : ℝ} (hk : 0 < k) (hs : 0 < s) (ha : 0 ≤ a)
    (hβ : 0 < β) (h : k ≤ C*s*a) (x : ℝ) :
    ((√(1+β/k))⁻¹ * (invStd s * x))^2 ≤ C/β * (√a * x)^2 := by
  have ht : 0 < 1+β/k := by positivity
  have he : β ≤ C*s*a*(1+β/k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h ht.le)
    rw [mul_add,mul_one,mul_div_cancel₀ _ hk.ne']
    exact le_add_of_nonneg_left hk.le
  rw [← mul_assoc,mul_pow,mul_pow,inv_pow,sq_sqrt ht.le,invStd_sq hs,
    mul_pow,sq_sqrt ha,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← mul_inv,inv_eq_one_div,div_mul_eq_mul_div]
  exact (div_le_div_iff₀ (mul_pos ht hs) hβ).mpr (by linarith only [he])

variable (s : Setup n m) (lam w β : ℝ) (X Z : Word (n+m))
local notation "K" => s.directHeat lam w
local notation "S" => s.oppositeHeat lam w
local notation "e" => axes (n+m)

def heated {α : Type} (U : α → Space (n+m)) :=
  centers e U (fun i => 1+β/(K) i)

def directTest := heated s lam w β (Sync.direct (s.run lam) X w)
def oppositeTest := heated s lam w β (Sync.opposite (s.run lam) Z w)
def lowTest := fstMap n m ∘ oppositeTest s lam w β Z
def test := heated s lam w β (Sync.reading (s.run lam) X Z w)

theorem split_test :
    test s lam w β X Z =
      fun ij => directTest s lam w β X ij.1 + oppositeTest s lam w β Z ij.2 := by
  funext ij
  exact map_add (diag e (fun i => (√(1+β/(K) i))⁻¹))
    (Sync.direct (s.run lam) X w ij.1) (Sync.opposite (s.run lam) Z w ij.2)

theorem test_apply (j : Z.I) (i : Fin (n+m)) :
    oppositeTest s lam w β Z j i = (√(1+β/(K) i))⁻¹ * (invStd ((S) i) * Z.X j i) := by
  have hh := diag_inner e (fun k => (√(1+β/(K) k))⁻¹) i (Sync.opposite (s.run lam) Z w j)
  simp only [axes,EuclideanSpace.basisFun_inner] at hh
  exact hh

def highDirect := highNoise s.d (s.d/s.q) (fun u => lam * bump u) w

def highTime := exp w * (1+β/highDirect s lam w)

theorem high_direct (i : Fin m) : (K) (Fin.natAdd n i) = highDirect s lam w := by
  rw [Setup.directHeat,Setup.run,Sync.full,Setup.L,cat_right]
  rfl

theorem high_time {C : ℝ} (hC : 0 < C) (hβ : 2*C ≤ β)
    (h : highDirect s lam w ≤ C*exp w) :
    1.6 ≤ highTime s lam w β ∧ 3/(1+highTime s lam w β) ≤ 3*C/β := by
  have hp : 0 < highDirect s lam w := exp_pos _
  have hb : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h₁ : β ≤ C*highTime s lam w β := by
    rw [highTime,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
    rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
    exact le_add_of_nonneg_left hp.le
  have h₂ : 2 ≤ highTime s lam w β :=
    (mul_le_mul_iff_right₀ hC).mp (by linarith only [h₁,hβ])
  refine ⟨by linarith only [h₂],(div_le_div_iff₀ (by linarith only [h₂]) hb).mpr ?_⟩
  linarith only [h₁,hC]

theorem test_blocks :
    oppositeTest s lam w β Z =
      fun j => stack (lowTest s lam w β Z j)
        (centers (axes m) (sndMap n m ∘ Z.X) (fun _ => highTime s lam w β) j) := by
  funext j
  apply stack_ext
  · intro i
    rw [stack_left]
    rfl
  · intro i
    rw [stack_right,test_apply,high_direct,s.heat_high lam w i]
    have hh := diag_inner (axes m) (fun _ => (√(highTime s lam w β))⁻¹) i (sndMap n m (Z.X j))
    simp only [axes,EuclideanSpace.basisFun_inner] at hh
    change _ = diag (axes m) (fun _ => (√(highTime s lam w β))⁻¹) (sndMap n m (Z.X j)) i
    rw [hh,invStd_eq (exp_pos w),highTime,sqrt_mul (exp_pos _).le,mul_inv]
    change _ = _ * Z.X j (Fin.natAdd n i)
    ring

theorem low_power {C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hk : ∀ i, 0 < (K) i) (ho : ∀ i, 0 < (S) i)
    (hl : ∀ i, (K) (Fin.castAdd m i) ≤ C*(S) (Fin.castAdd m i)*s.a i) :
    (∑ j, Z.p.prob j * ‖lowTest s lam w β Z j‖^2) ≤ C/β * SyncLabel.power s.L Z := by
  rw [SyncLabel.power_eq,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm (C/β)]
  refine mul_le_mul_of_nonneg_left ?_ (Z.p.nonneg j)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_add,mul_add]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  change (oppositeTest s lam w β Z j (Fin.castAdd m i))^2 ≤ _
  rw [test_apply,SyncLabel.displacement_coord,Setup.L,cat_left]
  exact signal_sq (hk _) (ho _) (s.a_pos i).le hβ (hl i) _

end Six.SyncProbe
