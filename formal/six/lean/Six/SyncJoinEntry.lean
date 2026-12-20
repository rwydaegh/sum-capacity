import Six.SyncJoinDecouple
import Six.SyncLabel
import Six.NoisyLaw

/-! Initial value of the finite synchronized path. The second word is
in the normalized coordinates of the proof. Only the displacement on the
first coordinates is multiplied by the fitted square roots. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Real Sync Finset
open HeatBlocks (rootMap)

variable {n m : ℕ}

structure Setup (n m : ℕ) where
  P : Fin n → ℝ
  t : Fin n → ℝ
  T : ℝ
  d : ℝ
  q : ℝ
  hp : ∀ i, 0 < P i
  ht : ∀ i, 0 < t i
  htT : ∀ i, t i < T
  hd : 0 < d
  hdq : d ≤ q

theorem finite_H {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Law ι) (x : ι → Space n) :
    H p.dist x = 2 * Entropy.entropy p x - n * (1 + log (2*π)) := by
  have he : Smoothed.density p.dist x = Entropy.pdf p x := by
    funext y
    change _ = ∑ i, atom p x i y
    simp only [GaussianBlock.atom_eq, Smoothed.density, Law.integral_dist, smul_eq_mul]
  simp only [H, Smoothed.entropy, he, Entropy.entropy, Entropy.loss]

theorem prod_mix (X Z : Word n) : X.p.dist.prod Z.p.dist = (ShiftLaw.mix X.p Z.p).dist := by
  have h : (X.p.dist.prod Z.p.dist).map id = (ShiftLaw.mix X.p Z.p).dist :=
    (Noisy.join_index X Z 1).map_eq
  rwa [Measure.map_id] at h

theorem centered_coord (X : Word n) (i : Fin n) : ∑ a, X.p.prob a * X.X a i = 0 := by
  have h := congrArg (EuclideanSpace.proj i) X.centered
  rw [map_sum, map_zero] at h
  exact h

theorem moment_two (X Z : Word n) (i : Fin n) (r : ℝ) :
    (∫ z, (X.X z.1 i + r * Z.X z.2 i)^2 ∂X.p.dist.prod Z.p.dist) =
      energy X.p X.X i + r^2 * energy Z.p Z.X i := by
  have he (a : X.I) :
      ∑ b, Z.p.prob b * (X.X a i + r * Z.X b i)^2 =
        X.X a i ^ 2 + r^2 * energy Z.p Z.X i := by
    have hu (b : Z.I) : Z.p.prob b * (X.X a i + r * Z.X b i)^2 =
        Z.p.prob b * (X.X a i)^2 + 2 * X.X a i * r * (Z.p.prob b * Z.X b i) +
        r^2 * (Z.p.prob b * Z.X b i ^ 2) := by ring
    simp only [hu, sum_add_distrib, ← mul_sum, ← sum_mul, centered_coord, Z.p.total,
      one_mul, mul_zero, add_zero, energy]
  rw [integral_prod _ Integrable.of_finite, Law.integral_dist]
  simp only [Law.integral_dist, smul_eq_mul, he, mul_add, sum_add_distrib, ← sum_mul,
    X.p.total, one_mul, energy]

namespace Setup

variable (s : Setup n m)

def a (i : Fin n) := p (s.P i) s.T (s.t i)

theorem a_pos (i) : 0 < s.a i := p_pos (s.hp i) (s.ht i) (s.htT i)

def L := cat (fun i => Axis.low (s.P i) (s.t i) s.T (s.hp i) (s.ht i) (s.htT i))
  (fun _ : Fin m => Axis.high)

def low (x z : Space (n+m)) : Space n :=
  (unstack n m x).1 + rootMap (axes n) s.a (unstack n m z).1

def high (x z : Space (n+m)) : Space m :=
  (unstack n m x).2 + √s.q • (unstack n m z).2

theorem low_coord (x z : Space (n+m)) (i : Fin n) :
    s.low x z i = x (Fin.castAdd m i) + √(s.a i) * z (Fin.castAdd m i) := by
  rw [low, PiLp.add_apply, root_apply]
  rfl

theorem high_coord (x z : Space (n+m)) (i : Fin m) :
    s.high x z i = x (Fin.natAdd n i) + √s.q * z (Fin.natAdd n i) := rfl

variable (X Z : Word (n+m)) (lam : ℝ)

def first (u : X.I × Z.I) := s.low (X.X u.1) (Z.X u.2)
def last (u : X.I × Z.I) := s.high (X.X u.1) (Z.X u.2)

theorem first_energy (i : Fin n) :
    moment (X.p.dist.prod Z.p.dist) (s.first X Z) i =
      energy X.p X.X (Fin.castAdd m i) + s.a i * energy Z.p Z.X (Fin.castAdd m i) := by
  simp only [moment, first, low_coord, moment_two, sq_sqrt (s.a_pos i).le]

private theorem ratio {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    invStd u * x + invStd (u/v) * y = (√u)⁻¹ * (x + √v * y) := by
  rw [invStd_eq hu, invStd_eq (div_pos hu hv), sqrt_div hu.le, inv_div]
  ring

theorem initial_reading :
    reading (clocks (full s.hd s.hdq lam s.L)) X Z (log (s.d/s.q)) =
      join (units s.t (s.first X Z)) (units (fun _ => s.d) (s.last X Z)) := by
  funext u
  apply stack_ext
  · intro i
    simp only [reading, sumCenters, direct, opposite, normalized, PiLp.add_apply,
      clocks, full, Axis.k_start, Axis.s_start, L, cat_left,
      join, stack_left, units_apply, first, low_coord]
    exact ratio (s.ht i) (s.a_pos i) _ _
  · intro i
    simp only [reading, sumCenters, direct, opposite, normalized, PiLp.add_apply,
      clocks, full, Axis.k_start, Axis.s_start, L, cat_right,
      join, stack_right, units_apply, last, high_coord]
    exact ratio s.hd (s.hd.trans_le s.hdq) _ _

theorem initial_H :
    jointEntropy (clocks (full s.hd s.hdq lam s.L)) X Z (log (s.d/s.q)) =
    H (X.p.dist.prod Z.p.dist)
      (join (units s.t (s.first X Z)) (units (fun _ => s.d) (s.last X Z))) := by
  rw [jointEntropy, initial_reading, prod_mix, finite_H]

def Wpower (Z : Word (n+m)) := ∑ i : Fin m, energy Z.p Z.X (Fin.natAdd n i)

theorem entry :
    startingEntropy s.hd s.hdq lam s.L X Z =
      heatedPsi (X.p.dist.prod Z.p.dist) (s.first X Z) (s.last X Z) s.P s.t (fun _ => s.d) -
        m*log (s.q+s.d) - s.q/(s.q+s.d)*(Wpower Z - m) := by
  rw [startingEntropy, initial_H, Fin.sum_univ_add]
  have hl (i : Fin n) :
      Axis.start s.q s.d (energy X.p X.X (Fin.castAdd m i))
        (energy Z.p Z.X (Fin.castAdd m i)) (s.L (Fin.castAdd m i)) =
      -reference (s.P i) (s.t i) (moment (X.p.dist.prod Z.p.dist) (s.first X Z) i) := by
    rw [L, cat_left, Axis.start, first_energy, reference, a]
    ring
  simp_rw [hl]
  simp only [L, cat_right, Axis.start, heatedPsi, sum_neg_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Wpower]
  ring

end Setup
end Six.SyncJoin
