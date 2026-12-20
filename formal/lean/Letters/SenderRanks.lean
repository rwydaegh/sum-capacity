import Letters.SenderTrace
import Letters.ScoreSplit
import Letters.ScoreUpper
import Letters.SenderMonotone
import Letters.SenderReflection

/-!
# Private rates and the ranks of the selected subspaces

Use an eigenbasis of the first unit score covariance. Assign each axis to
the sender with smaller projected score energy, breaking ties in favor
of the first. The same choice controls the loss at the unit noise level
and the two private advantages. All bounds below use the original senders
as arguments. The score experiments use the indicated scaled inputs.
-/

noncomputable section

namespace Letters.Sender

open Real MeasureTheory InformationTheory Channel ScoreSplit Finset
open scoped ENNReal

variable {n : ℕ} (u v : Sender n) {a b g : ℝ}

/-- Noise correlation after raising both variances to one. -/
def rankCorr (g : ℝ) := √(√g * (1 - √g))

def rankFactor (g : ℝ) := Subspace.factor (rankCorr g) (Price.L g)

def rankError (g : ℝ) := 1 + Price.L g * exp (Price.L g) * rankFactor g

def rankBasis (g : ℝ) := basis (u.mul (√g))

/-- The selected indices for the first sender. The second uses the complement. -/
def rankAxes (a g : ℝ) :=
  chosen (diag (u.mul (√g)) (u.rankBasis g)) (diag (v.mul (-a)) (u.rankBasis g))

def rankRisk (a g : ℝ) :=
  Subspace.risk (weight n)
    (diag (u.mul (√g)) (u.rankBasis g)) (diag (v.mul (-a)) (u.rankBasis g))

theorem rankCorr_range (hg : 0 < g) (hg' : g < 1) :
    0 < rankCorr g ∧ rankCorr g < 1 := by
  have hp := sqrt_pos.mpr hg
  have hs : √g < 1 := by nlinarith [sq_sqrt hg.le]
  have h := mul_pos hp (sub_pos.mpr hs)
  refine ⟨sqrt_pos.mpr h, ?_⟩
  unfold rankCorr
  nlinarith [sq_sqrt h.le, sq_nonneg (√g - 1/2)]

theorem rankFactor_pos (hg : 0 < g) (hg' : g < 1) : 0 < rankFactor g := by
  obtain ⟨hρ, hρ'⟩ := rankCorr_range hg hg'
  have hc := Subspace.coeff_pos hρ hρ'
  have hs := Subspace.step_pos hρ' (Price.L_pos hg hg')
  unfold rankFactor Subspace.factor
  positivity

theorem rankError_pos (hg : 0 < g) (hg' : g < 1) : 0 < rankError g := by
  have hc := rankFactor_pos hg hg'
  have hs := Price.L_pos hg hg'
  unfold rankError
  positivity

section Derivative

variable (e : OrthonormalBasis (Fin n) ℝ (Space n))

def axisProfile (s : ℝ) (i : Fin n) := u.projected (exp s) (e i)

theorem derivative_axisProfile (hn : 0 < (n : ℝ)) (t : ℝ) :
    Subspace.derivative (weight n) (u.axisProfile e) t =
      1 - exp (-t) * (u.profile hn).K (exp (-t)) := by
  rw [Subspace.derivative, u.profile_K hn (exp_pos _) e]
  simp only [axisProfile, mul_sub, mul_one, sum_sub_distrib, ScoreSplit.weight_sum hn]
  simp only [weight, ← mul_sum]
  ring

/-- Monotonicity of the marginal information is enough to integrate the
derivative. No continuity of the projected Fisher energies is assumed. -/
theorem derivative_integral (hn : 0 < (n : ℝ)) (L : ℝ) :
    IntervalIntegrable (Subspace.derivative (weight n) (u.axisProfile e)) volume 0 L ∧
      (∫ t in (0 : ℝ)..L, Subspace.derivative (weight n) (u.axisProfile e) t) =
        2 / (n : ℝ) * (u.info (exp L) - u.info 1) := by
  let F := TwoObservations.F (u.profile hn)
  have hd (t : ℝ) : HasDerivAt F (Subspace.derivative (weight n) (u.axisProfile e) t) t := by
    rw [u.derivative_axisProfile e hn]
    exact (TwoObservations.derivative hn _ _).1
  have hm : Monotone F := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv, u.derivative_axisProfile e hn]
      exact (TwoObservations.derivative hn _ _).2
  have hi := (hm.monotoneOn (Set.uIcc 0 L)).intervalIntegrable_deriv
  rw [show Subspace.derivative (weight n) (u.axisProfile e) = deriv F from
    funext fun t => (hd t).deriv.symm]
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hd s).differentiableAt.hasDerivAt) hi]
  simp only [F, TwoObservations.F, profile_info, exp_zero, mul_sub]

theorem gain_integral (a : ℝ) (hb : b ^ 2 = g) (hg : 0 < g) (hn : 0 < (n : ℝ)) :
    u.gain v a b ≤ ∫ t in (0 : ℝ)..Price.L g,
      Subspace.derivative (weight n) ((u.mul (√g)).axisProfile e) t := by
  rw [((u.mul (√g)).derivative_integral e hn _).2, Price.L, exp_neg, exp_log hg]
  exact u.gain_le v a (Nat.cast_pos.mp hn) hb hg

end Derivative

/-- The stronger observation includes labels. Adding independent noise
to its first coordinate gives the unit-variance score experiment. -/
theorem rank_information (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg' : g < 1) (hn : 0 < (n : ℝ)) :
    (u.mul (√g)).unitInfo (v.mul (-a)) (rankCorr g) ≤
      ENNReal.ofReal (n * u.gap v a b g / 2) := by
  let μ := SharedLabels.observed u v a g
  have hf : klDiv μ (μ.fst.prod μ.snd) ≠ ∞ :=
    (SharedLabels.kl_observed u v a hg hg'.le).1
  have he : 2 / (n : ℝ) * (klDiv μ (μ.fst.prod μ.snd)).toReal ≤ u.gap v a b g :=
    u.shared_le v ha hb hg hg'.le hn
  rw [unitInfo, SharedNoise.unitInfo_eq]
  refine (SharedNoise.unit_le u v (a := a) hg hg'.le).trans ?_
  change klDiv μ (μ.fst.prod μ.snd) ≤ _
  rw [← ENNReal.ofReal_toReal hf]
  apply ENNReal.ofReal_le_ofReal
  field_simp at he ⊢
  linarith only [he]

/-- The diagonal score energies are unchanged by the reflection in the
second observation. This leaves both signs of the cross gains available. -/
theorem rank_diag_eq (ha : a ^ 2 = g) (e : OrthonormalBasis (Fin n) ℝ (Space n)) :
    diag (v.mul (-a)) e = diag (v.mul (√g)) e := by
  have hg : 0 ≤ g := ha ▸ sq_nonneg _
  funext i
  exact v.projected_mul_eq (by rw [neg_sq, ha, sq_sqrt hg]) one_pos (e i)

/-- The selected complementary ranks and the total risk are controlled
by the same private gap, with constants depending only on the gain. -/
theorem rank_control (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg' : g < 1) (hn : 0 < (n : ℝ)) :
    u.rankRisk v a g ≤ rankFactor g * u.gap v a b g ∧
    |u.gain v a b - ((u.rankAxes v a g).card : ℝ) / n * Price.L g| ≤
      rankError g * u.gap v a b g ∧
    |v.gain u b a - ((u.rankAxes v a g)ᶜ.card : ℝ) / n * Price.L g| ≤
      rankError g * u.gap v a b g := by
  let e := u.rankBasis g
  let U := u.mul (√g)
  let V := v.mul (√g)
  let p := diag U e
  let r := diag (v.mul (-a)) e
  have hg₀ : 0 < g := by linarith
  obtain ⟨hρ, hρ'⟩ := rankCorr_range hg₀ hg'
  have hL := Price.L_pos hg₀ hg'
  have hd := u.gap_nonneg v ha hb hg hg'.le hn
  obtain ⟨hi, h⟩ := u.trace_bound v e ha hb hg
    (Subspace.step_pos hρ' hL).le (min_le_left _ _) hn
  have hs := ScoreSplit.score_bound _ _ hn hρ hρ'
    (u.rank_information v ha hb hg hg' hn) hd
  have he : r = diag V e := v.rank_diag_eq ha e
  have hc := Subspace.rank_control (w := weight n) (p := p) (r := r)
    (K := U.axisProfile e) (J := V.axisProfile e)
    weight_nonneg (ScoreSplit.weight_sum hn) (diag_mem U e)
    (diag_mem (v.mul (-a)) e) hρ hρ' hL hd hs
    (fun s ht => U.monotoneAt e e.norm_eq_one ht.1)
    (fun s ht => by rw [he]; exact V.monotoneAt e e.norm_eq_one ht.1)
    hi h (U.derivative_integral e hn _).1 (V.derivative_integral e hn _).1
    (u.gain_integral v e a hb hg₀ hn) (v.gain_integral u e b ha hg₀ hn)
    (fun t ht => U.below e e.norm_eq_one ht.1)
    (fun t ht => by rw [he]; exact V.below e e.norm_eq_one ht.1)
    (by unfold gap; ring)
  obtain ⟨hrisk, h₁, h₂⟩ := hc
  rw [share_eq] at h₁
  rw [share_compl p r hn] at h₂
  exact ⟨hrisk, h₁, h₂⟩

section Traces

variable (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n)) {t : ℝ}

/-- The Fisher trace on a subset of the basis vectors, before division
by the full dimension. -/
def activeTrace (t : ℝ) := ∑ i ∈ s, u.projected t (e i)

/-- The total mean squared error on the specified axes. The rank estimate
uses this quantity on the complement of the active set. -/
def errorTrace (t : ℝ) := ∑ i ∈ s, (t - t ^ 2 * u.projected t (e i))

theorem activeTrace_nonneg (t : ℝ) : 0 ≤ u.activeTrace e s t :=
  sum_nonneg fun i _ => u.projected_nonneg t (e i)

theorem errorTrace_nonneg (ht : 0 < t) : 0 ≤ u.errorTrace e s t := by
  refine sum_nonneg fun i _ => ?_
  simpa only [e.norm_eq_one, one_pow, mul_one] using
    (integral_nonneg (fun _ => sq_nonneg _)).trans_eq (u.mmse_eq ht (e i))

theorem activeTrace_le (ht : 1 ≤ t) : u.activeTrace e s t ≤ u.activeTrace e s 1 :=
  sum_le_sum fun i _ => u.projected_antitone one_pos ht (e i)

theorem errorTrace_le (ht : 0 < t) (ht' : t ≤ 1) :
    u.errorTrace e s t ≤ u.errorTrace e s 1 := by
  refine sum_le_sum fun i _ => ?_
  simpa only [e.norm_eq_one, one_pow, mul_one] using u.mmse_monotone ht ht' (e i)

theorem activeTrace_mul_eq (hab : a ^ 2 = b ^ 2) (ht : 0 < t) :
    (u.mul a).activeTrace e s t = (u.mul b).activeTrace e s t :=
  sum_congr rfl fun i _ => u.projected_mul_eq hab ht (e i)

theorem errorTrace_mul_eq (hab : a ^ 2 = b ^ 2) (ht : 0 < t) :
    (u.mul a).errorTrace e s t = (u.mul b).errorTrace e s t := by
  refine sum_congr rfl fun i _ => ?_
  rw [u.projected_mul_eq hab ht]

theorem activeTrace_eq (ht : 0 < t) :
    u.activeTrace e s t = ∫ w, ‖ScoreAxes.proj e s (u.f t w.1 w.2)‖ ^ 2 ∂u.law :=
  (ScoreAxes.proj_energy e s u (u.memLp_f ht)).symm

theorem errorTrace_eq (ht : 0 < t) :
    u.errorTrace e s t =
      ∫ w, ‖ScoreAxes.proj e s (√t • w.2 - t • u.f t w.1 w.2)‖ ^ 2 ∂u.law := by
  have hn : MemLp (fun w => w.2) 2 u.law :=
    (ProbabilityTheory.IsGaussian.memLp_two_id (μ := ProbabilityTheory.stdGaussian (Space n))).comp_snd _
  have hi := (hn.const_smul (√t)).sub ((u.memLp_f ht).const_smul t)
  simp_rw [ScoreAxes.proj_sq]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [u.mmse_eq ht, e.norm_eq_one, one_pow, mul_one]
  · exact fun i _ => (hi.const_inner (𝕜 := ℝ) (e i)).integrable_sq

end Traces

/-- Decomposition into active Fisher energy and inactive estimation error.
Both senders here use the same positive change of units. -/
theorem rank_risk_eq (ha : a ^ 2 = g) (hn : 0 < (n : ℝ)) :
    let e := u.rankBasis g
    let s := u.rankAxes v a g
    (u.mul (√g)).activeTrace e s 1 + (v.mul (√g)).activeTrace e sᶜ 1 +
      ((u.mul (√g)).errorTrace e sᶜ 1 + (v.mul (√g)).errorTrace e s 1) =
        n * u.rankRisk v a g := by
  dsimp only [rankAxes, rankRisk]
  rw [v.rank_diag_eq ha, Subspace.risk, mul_add, ← active_sum _ _ hn, ← inactive_sum _ _ hn]
  simp only [activeTrace, errorTrace, one_pow, one_mul, ScoreSplit.diag]

theorem rankRisk_nonneg (a g : ℝ) : 0 ≤ u.rankRisk v a g := by
  obtain ⟨hl, hr, _⟩ := Subspace.trace_bound weight_nonneg
    (diag_mem (u.mul (√g)) (u.rankBasis g)) (diag_mem (v.mul (-a)) (u.rankBasis g))
  exact add_nonneg hl hr

theorem rank_active_le_risk (ha : a ^ 2 = g) (hn : 0 < (n : ℝ)) :
    let e := u.rankBasis g
    let s := u.rankAxes v a g
    (u.mul (√g)).activeTrace e s 1 / n + (v.mul (√g)).activeTrace e sᶜ 1 / n ≤
      u.rankRisk v a g := by
  dsimp only
  rw [← add_div, div_le_iff₀ hn, mul_comm (u.rankRisk _ _ _), ← u.rank_risk_eq v ha hn]
  exact le_add_of_nonneg_right (add_nonneg
    (errorTrace_nonneg _ _ _ one_pos) (errorTrace_nonneg _ _ _ one_pos))

theorem rank_active (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg' : g < 1) (hn : 0 < (n : ℝ)) :
    let e := u.rankBasis g
    let s := u.rankAxes v a g
    (u.mul (√g)).activeTrace e s 1 / n + (v.mul (√g)).activeTrace e sᶜ 1 / n ≤
      rankFactor g * u.gap v a b g :=
  (u.rank_active_le_risk v ha hn).trans (u.rank_control v ha hb hg hg' hn).1


/-- The private part of `T - S` is determined by the second rank up
to a term proportional to the gap. -/
theorem rank_difference (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg' : g < 1) (hn : 0 < (n : ℝ)) :
    let β := ((u.rankAxes v a g)ᶜ.card : ℝ) / n
    |u.gain v a b - v.gain u b a - (Price.L g - 2 * Price.L g * β)| ≤
      (2 * rankError g) * u.gap v a b g := by
  intro β
  obtain ⟨_, h₁, h₂⟩ := u.rank_control v ha hb hg hg' hn
  have he : ((u.rankAxes v a g).card : ℝ) / n = 1 - β := by
    unfold β
    rw [card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using card_le_univ (u.rankAxes v a g)),
      sub_div, div_self hn.ne']
    ring
  rw [he] at h₁
  change |v.gain u b a - β * Price.L g| ≤ _ at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

end Letters.Sender

