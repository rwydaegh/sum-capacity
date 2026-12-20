import Six.SyncJoinYoung
import Six.SyncJoinDensity
import Six.SyncJoinFields

/-! The two pointwise inequalities from the posterior decomposition.
The loss paid for the projected square and the discrepancy of the
low clocks have explicit common constants. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Finset
open scoped RealInnerProductSpace

def referenceRate (lam w : ℝ) := 1/(1+exp w)^2 + lam*bump w + 1

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m))
  (p : s.Part X Z lam) (w : ℝ)

def displacementRow (i : Fin (n+m)) :=
  s.weight i * C (axes (n+m)) Z.p Z.X i i

theorem row_nn (i : Fin (n+m)) : 0 ≤ s.displacementRow Z i := by
  refine mul_nonneg ?_ (C_nonneg _ _ _ _)
  rw [weight]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [cat_left]
    exact (s.a_pos j).le
  · rw [cat_right]
    exact zero_le_one

theorem high_ref (i) (hi : i ∈ highs n m) :
    SyncJoin.speed (s.run lam i) w + s.rates lam w i = referenceRate lam w := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  change SyncJoin.speed (s.run lam (Fin.natAdd n j)) w + s.rates lam w (Fin.natAdd n j) = _
  rw [rates,run,full,L,cat_right]
  change 1/(1+exp w)^2*(1+(0:ℝ))^2 + lam*bump w + 1/(1+exp w)^2*(1+exp w)^2 = _
  rw [add_zero,one_pow,mul_one,div_mul_cancel₀ _ (by positivity)]
  rfl

theorem reference_le (hb : ∀ w ∈ J, lam*bump w ≤ 1/10) (hw : w ∈ wide) :
    referenceRate lam w ≤ 2 := by
  have hu : lam*bump w ≤ 1/10 := by
    by_cases h : w ∈ J
    · exact hb w h
    have hz : bump w = 0 := by
      by_contra hn
      exact h (central_subset (Set.Ioo_subset_Icc_self (bump_support (subset_tsupport bump hn))))
    rw [hz,mul_zero]
    norm_num
  have he : 3/10 ≤ exp w := (log_le_iff_le_exp (by norm_num)).mp hw.1
  have hh : 1/(1+exp w)^2 ≤ 9/10 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [he,sq_nonneg (exp w-3/10)]
  unfold referenceRate
  linarith only [hu,hh]

def crossPosterior := gamma X.p Z.p (direct (s.run lam) X w) (opposite (s.run lam) Z w)

theorem cross_nn : 0 ≤ s.crossPosterior lam X Z w := by
  have hp := posterior X.p Z.p (direct (s.run lam) X w) (opposite (s.run lam) Z w)
  unfold crossPosterior
  linarith only [hp.1,hp.2]

theorem cross_le (h : s.early) (hw : w ∈ wide) :
    s.crossPosterior lam X Z w ≤ 25*p.leftover w := by
  have he : 3/10 ≤ exp w := (log_le_iff_le_exp (by norm_num)).mp hw.1
  have hv : 1/25 ≤ (exp w)^2/(1+exp w)^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [he,sq_nonneg (exp w-3/10)]
  have hu : (exp w)^2/(1+exp w)^2 * s.crossPosterior lam X Z w ≤ p.leftover w :=
    p.gap_cost w (Part.span_wide h hw)
  linarith only [hu,mul_le_mul_of_nonneg_right hv (s.cross_nn lam X Z w)]

structure Speeds (σ : ℝ) : Prop where
  rate : ∀ i, 1/100 ≤ (s.run lam i).rate w
  h : ∀ i, (s.run lam i).h w ∈ Set.Icc (0:ℝ) 1
  heat : ∀ i, s.oppositeHeat lam w i ∈ Set.Icc (1/4:ℝ) 5
  direct : ∀ i, 1/100 ≤ SyncJoin.speed (s.run lam i) w
  opposite : ∀ i, 1/100 ≤ s.rates lam w i
  drift : ∀ i ∈ lows n m,
    |SyncJoin.speed (s.run lam i) w + s.rates lam w i - referenceRate lam w| ≤ σ

/-- Two posterior differences on the common Gaussian space. The
decomposition only concerns one value of the parameter. -/
structure Posterior (Q : Field X Z) where
  dx : Field X Z
  dz : Field X Z
  g : Fin (n+m) → ℝ
  cross : ∑ i, g i = s.crossPosterior lam X Z w
  signed : ∀ i ∈ lows n m, (g i)^2 ≤ 4*‖dx i‖^2*s.displacementRow Z i
  identity : interactionRate X Z (s.run lam) w =
    ∑ i, ((SyncJoin.speed (s.run lam i) w + s.rates lam w i)*g i -
      SyncJoin.speed (s.run lam i) w * ‖dx i‖^2 - s.rates lam w i * ‖dz i‖^2)
  high : s.turn X Z lam w - s.risk lam X w =
    (∑ i ∈ highs n m, ‖dx i‖^2) - ∑ i ∈ highs n m, g i
  square : (∑ i, (s.run lam i).rate w *
    ‖(s.combined lam X Z w - Q) i - (1+(s.run lam i).h w) • dx i -
      (1+s.oppositeHeat lam w i) • dz i‖^2) ≤ p.leftover w

variable {s lam X Z p w}

theorem pointwise (h : s.early) (hb : ∀ w ∈ J, lam*bump w ≤ 1/10) (hw : w ∈ wide)
    (rates : s.Speeds lam w p.σ) (Q : Field X Z) (t : s.Posterior lam X Z p w Q) :
    ‖s.combined lam X Z w - Q‖^2 ≤ p.pay 26000000 21600 w ∧
    |s.turn X Z lam w - s.risk lam X w| ≤ p.pay 26000000 21600 w + 2*SyncLabel.power s.L Z := by
  let dx := fun i => ‖t.dx i‖^2
  let dz := fun i => ‖t.dz i‖^2
  have hx (i) : 0 ≤ dx i := sq_nonneg _
  have hz (i) : 0 ≤ dz i := sq_nonneg _
  have hΓ := s.cross_nn lam X Z w
  have hr := discrepancy t.g dx dz (s.displacementRow Z)
    (fun i => SyncJoin.speed (s.run lam i) w) (s.rates lam w)
    (split_axes n m).1 (split_axes n m).2 hx hz (s.row_nn Z) rates.direct rates.opposite
    t.signed rates.drift (s.high_ref lam w) (reference_le lam w hb hw) hΓ t.cross t.identity
  have he : (∑ i ∈ lows n m, s.displacementRow Z i) = SyncLabel.power s.L Z :=
    s.low_power_eq Z
  rw [he] at hr
  have hu : 0 ≤ SyncLabel.power s.L Z := he ▸ sum_nonneg (fun i _ => s.row_nn Z i)
  have hc := separate_cost (d := excess dx dz) (sum_nonneg fun i _ => add_nonneg (hx i) (hz i))
    hu hΓ (s.cross_le lam X Z p w h hw) hr
  constructor
  · have hs := sum_le_sum (s := univ) (fun i _ => separate_row ((s.combined lam X Z w - Q) i)
      (t.dx i) (t.dz i) (rates.h i) (rates.heat i) (rates.rate i))
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
    rw [PiLp.norm_sq_eq_of_L2]
    exact hs.trans ((add_le_add (mul_le_mul_of_nonneg_left t.square (by norm_num : (0:ℝ) ≤ 300))
      le_rfl).trans hc.1)
  · have hf := signed_difference t.g dx dz (s.displacementRow Z) (split_axes n m).1 (split_axes n m).2
      hx hz (s.row_nn Z) t.signed hΓ t.cross
    rw [he] at hf
    rw [t.high]
    exact hf.trans hc.2

end Six.SyncJoin.Setup
