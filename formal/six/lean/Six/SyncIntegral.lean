import Six.SyncFlow
import Six.SyncFullClock

/-! Integrating the three-block entropy comparison on the whole half-line.
The second word can have arbitrary dependence between its coordinates.
All energies and entropies use the original finite laws. -/

noncomputable section
namespace Six.Sync

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open Letters.ShiftLaw Real Set MeasureTheory Filter
open scoped Topology Interval

variable {n : ℕ} {A B : ℝ} (C : Fin n → FullClock A) (X Z : Word n)

/-- A fixed representation of the six coefficient functions of each clock.
All finite truncations use these very same functions. -/
def clocks (k : Fin n) : Clock A A := (C k).finite A

def terminalEntropy : ℝ :=
  2 * entropy X.p (normalized X (fun k => (C k).T)) - n * (1 + log (2 * π))

def terminalBudget : ℝ :=
  ∑ k, (C k).cost * energy X.p X.X k

private theorem entropy_first (x : X.I → Space n) :
    entropy (mix X.p Z.p) (fun ij => x ij.1) = entropy X.p x := by
  have he : pdf (mix X.p Z.p) (fun ij => x ij.1) = pdf X.p x := by
    funext y
    change (∑ ij, atom (mix X.p Z.p) (fun ij => x ij.1) ij y) = ∑ i, atom X.p x i y
    simp only [Fintype.sum_prod_type, GaussianBlock.atom_eq, mix, ← Finset.sum_mul,
      ← Finset.mul_sum, Z.p.total, mul_one]
  simp only [entropy, Entropy.loss, he]

private theorem invStd_limit : Tendsto invStd atTop (𝓝 0) := by
  have he : Tendsto (fun u : ℝ => -log u / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_log_atTop).atBot_div_const (by norm_num : (0 : ℝ) < 2)
  exact tendsto_exp_atBot.comp he

theorem reading_limit :
    Tendsto (reading (clocks C) X Z) atTop
      (𝓝 (fun ij : X.I × Z.I => normalized X (fun k => (C k).T) ij.1)) := by
  apply tendsto_pi_nhds.mpr
  intro ij
  have h (k : Fin n) :
      Tendsto (fun w => reading (clocks C) X Z w ij k) atTop
        (𝓝 (normalized X (fun k => (C k).T) ij.1 k)) := by
    have hu := ((((C k).k_end.log (C k).T_pos.ne').neg.div_const 2).rexp).mul_const (X.X ij.1 k)
    have hv := (invStd_limit.comp (C k).s_end).mul_const (Z.X ij.2 k)
    have hh := hu.add hv
    rw [zero_mul, add_zero] at hh
    exact hh
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr h))

theorem jointEntropy_limit :
    Tendsto (jointEntropy (clocks C) X Z) atTop (𝓝 (terminalEntropy C X)) := by
  have h := (differentiable_entropy (mix X.p Z.p) (E := Space n)).continuous.continuousAt.tendsto.comp
    (reading_limit C X Z)
  rw [entropy_first] at h
  exact (h.const_mul 2).sub_const _

theorem budget_limit :
    Tendsto (budget (clocks C) X Z) atTop (𝓝 (terminalBudget C X)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  have hi := ((C k).charge_end.mul_const (energy X.p X.X k))
  have hs : Tendsto (fun w => 1+(clocks C k).s w) atTop atTop :=
    tendsto_atTop_mono (fun w => le_add_of_nonneg_left zero_le_one) (C k).s_end
  have hz : Tendsto (fun w => energy Z.p Z.X k / (1 + (clocks C k).s w)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have hf : Tendsto (fun w => 1 / (clocks C k).s w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (C k).s_end
  have ho := (hi.add hz).add ((f_cont (le_refl 0)).tendsto.comp hf)
  rw [f_zero, add_zero, add_zero] at ho
  exact ho

theorem remainder_on (b : ℝ) :
    remainder (fun i => (C i).finite b) X Z = remainder (clocks C) X Z := by
  funext t
  simp only [remainder, direct, opposite, clocks, FullClock.same_k, FullClock.same_s,
    FullClock.same_h, FullClock.same_rate]

theorem acceleration_on (b : ℝ) :
    acceleration (fun i => (C i).finite b) X Z = acceleration (clocks C) X Z := by
  funext t
  simp only [acceleration, direct, opposite, clocks, FullClock.same_k, FullClock.same_s,
    FullClock.same_acc]

theorem jointEntropy_on (b : ℝ) :
    jointEntropy (fun i => (C i).finite b) X Z = jointEntropy (clocks C) X Z := by
  funext t
  simp only [jointEntropy, reading, direct, opposite, clocks,
    FullClock.same_k, FullClock.same_s]

theorem budget_on (b : ℝ) :
    budget (fun i => (C i).finite b) X Z = budget (clocks C) X Z := by
  funext t
  simp only [budget, correction, clocks, FullClock.same_charge, FullClock.same_s]

theorem finite_consistency (hab : A ≤ B) :
    IntervalIntegrable (remainder (clocks C) X Z) volume A B ∧
    IntervalIntegrable (acceleration (clocks C) X Z) volume A B ∧
    jointEntropy (clocks C) X Z A = jointEntropy (clocks C) X Z B +
      (budget (clocks C) X Z A - budget (clocks C) X Z B) -
      (∫ t in A..B, remainder (clocks C) X Z t) +
      ∫ t in A..B, acceleration (clocks C) X Z t := by
  let D := fun k => (C k).finite B
  have hi := remainder_integral D X Z hab
  have h := And.intro hi.1 (And.intro hi.2.1 (flow D X Z hab))
  unfold D at h
  rw [remainder_on C X Z B, acceleration_on C X Z B, jointEntropy_on C X Z B,
    budget_on C X Z B] at h
  exact h

theorem remainder_positive {t : ℝ} (ht : A ≤ t) :
    0 ≤ remainder (clocks C) X Z t := by
  have h := remainder_nonneg (fun k => (C k).finite t) X Z (right_mem_Icc.mpr ht)
  simp only [remainder, direct, opposite, FullClock.same_k, FullClock.same_s,
    FullClock.same_h, FullClock.same_rate] at h
  exact h

theorem acceleration_zero {w : ℝ} (hw : log (3/2) ≤ w) :
    acceleration (clocks C) X Z w = 0 := by
  have he : (fun k => (clocks C k).acc w) = fun _ => 0 :=
    funext fun k => (C k).acc_end w hw
  have hz : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Space n) = 0 := rfl
  unfold acceleration
  rw [he]
  simp [perturb, hz]

theorem acceleration_integrable :
    IntegrableOn (acceleration (clocks C) X Z) (Ioi A) := by
  let B := max A (log (3/2))
  have hB : A ≤ B := le_max_left _ _
  rw [← Ioc_union_Ioi_eq_Ioi hB, integrableOn_union]
  refine ⟨(finite_consistency C X Z hB).2.1.1, ?_⟩
  have he : EqOn (acceleration (clocks C) X Z) (fun _ => 0) (Ioi B) :=
    fun _ hw => acceleration_zero C X Z ((le_max_right _ _).trans (mem_Ioi.mp hw).le)
  exact (integrableOn_congr_fun he measurableSet_Ioi).mpr (integrable_zero _ _ _)

private theorem partial_limit :
    Tendsto (fun u => ∫ t in A..u, ‖remainder (clocks C) X Z t‖) atTop
      (𝓝 (terminalEntropy C X + (budget (clocks C) X Z A - terminalBudget C X) -
        jointEntropy (clocks C) X Z A + ∫ t in Ioi A, acceleration (clocks C) X Z t)) := by
  have hj := intervalIntegral_tendsto_integral_Ioi A (acceleration_integrable C X Z)
    (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id)
  have hb := (budget_limit C X Z).const_sub (budget (clocks C) X Z A)
  refine ((((jointEntropy_limit C X Z).add hb).sub_const
    (jointEntropy (clocks C) X Z A)).add hj).congr' ?_
  filter_upwards [eventually_ge_atTop A] with u hu
  have he := (finite_consistency C X Z hu).2.2
  have hn : (∫ t in A..u, ‖remainder (clocks C) X Z t‖) =
      ∫ t in A..u, remainder (clocks C) X Z t := by
    rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hu]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      Real.norm_of_nonneg (remainder_positive C X Z ht.1.le)
  rw [hn]
  linarith only [he]

theorem remainder_integrable :
    IntegrableOn (remainder (clocks C) X Z) (Ioi A) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto _ A (fun u => ?_)
    (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id) (partial_limit C X Z)
  rcases le_total A u with hu | hu
  · exact (finite_consistency C X Z hu).1.1
  · rw [Ioc_eq_empty_of_le hu]
    exact integrableOn_empty

theorem integral_remainder_nonneg :
    0 ≤ ∫ t in Ioi A, remainder (clocks C) X Z t :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => remainder_positive C X Z (mem_Ioi.mp ht).le

/-- Integrated entropy identity up to infinite time, with genuine
Lebesgue integrals. The energy of the second word is included only
in the initial budget. Its terminal coefficient is zero. -/
theorem flow_infinite :
    jointEntropy (clocks C) X Z A = terminalEntropy C X +
      (budget (clocks C) X Z A - terminalBudget C X) -
      (∫ t in Ioi A, remainder (clocks C) X Z t) +
      ∫ t in Ioi A, acceleration (clocks C) X Z t := by
  have hr := intervalIntegral_tendsto_integral_Ioi A (remainder_integrable C X Z)
    (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id)
  have hj := intervalIntegral_tendsto_integral_Ioi A (acceleration_integrable C X Z)
    (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id)
  have hb := (budget_limit C X Z).const_sub (budget (clocks C) X Z A)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((((jointEntropy_limit C X Z).add hb).sub hr).add hj) ?_
  filter_upwards [eventually_ge_atTop A] with u hu
  exact (finite_consistency C X Z hu).2.2

end Six.Sync
