import Letters.SenderGain
import Letters.SenderFisher
import Letters.SharedLabels
import Letters.Subspace

/-! The two-observation comparison for finite senders. Averaging over the
two independent labels leaves exactly the two marginal Fisher traces.
The chosen orthonormal basis need not diagonalize either matrix. -/
noncomputable section

namespace Letters.Sender

open Real MeasureTheory InformationTheory Channel Entropy Finset
open InformationDerivative

variable {n : ℕ} (u v : Sender n) {a b g y z : ℝ}

/-- The two arguments are the unscaled senders. -/
def gap (a b g : ℝ) := Price.L g - u.gain v a b - v.gain u b a

def sharedMean (a g y : ℝ) :=
  ∑ i, u.r.prob i * ∑ j, v.r.prob j *
    PrivateComparison.sharedAt (u.q i) (v.q j) u.X v.X a g y

private theorem average (f : u.W → v.W → ℝ) :
    (∑ p, (ShiftLaw.mix u.r v.r).prob p * f p.1 p.2) =
      ∑ i, u.r.prob i * ∑ j, v.r.prob j * f i j := by
  simp only [ShiftLaw.mix, Fintype.sum_prod_type, mul_sum, mul_assoc]

private theorem reverse (f : v.W → u.W → ℝ) :
    (∑ p, (ShiftLaw.mix u.r v.r).prob p * f p.2 p.1) =
      ∑ j, v.r.prob j * ∑ i, u.r.prob i * f j i := by
  simp only [ShiftLaw.mix,Fintype.sum_prod_type,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm (u.r.prob i)]

private theorem left_K (g t : ℝ) (hn : 0 < (n : ℝ)) :
    (Labels.profile (ShiftLaw.mix u.r v.r) (fun p =>
      PrivateComparison.privateProfile (u.q p.1) u.X g hn)).K t =
      ((u.mul (√g)).profile hn).K t := by
  let f := fun i => (PrivateComparison.privateProfile (u.q i) u.X g hn).K t
  change (∑ p, (ShiftLaw.mix u.r v.r).prob p * f p.1) = ∑ i, u.r.prob i * f i
  rw [average u v (fun i _ => f i)]
  simp only [← sum_mul,v.r.total,one_mul]

private theorem right_K (g t : ℝ) (hn : 0 < (n : ℝ)) :
    (Labels.profile (ShiftLaw.mix u.r v.r) (fun p =>
      PrivateComparison.privateProfile (v.q p.2) v.X g hn)).K t =
      ((v.mul (√g)).profile hn).K t := by
  let f := fun j => (PrivateComparison.privateProfile (v.q j) v.X g hn).K t
  change (∑ p, (ShiftLaw.mix u.r v.r).prob p * f p.2) = ∑ j, v.r.prob j * f j
  rw [reverse u v (fun j _ => f j)]
  simp only [← sum_mul,u.r.total,one_mul]

theorem sharedMean_nonneg (hg : 1/4 ≤ g) (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) :
    0 ≤ u.sharedMean v a g y :=
  sum_nonneg fun i _ => mul_nonneg (u.r.nonneg i) (sum_nonneg fun j _ =>
    mul_nonneg (v.r.nonneg j) (PrivateComparison.sharedAt_nonneg _ _ _ _ hg hy hy'))

/-- The comparison retains the information shared by the two observations
in each order. Only the Fisher traces use the scaled signals. -/
theorem comparison (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1/4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) (hn : 0 < (n : ℝ)) :
    2 / (n : ℝ) * (u.sharedMean v a g y + v.sharedMean u b g y) ≤
      u.gap v a b g + ∫ s in (0 : ℝ)..(2*y), TwoObservations.q
        ((u.mul (√g)).profile hn) ((v.mul (√g)).profile hn) s := by
  have h := PrivateComparison.comparison_labels (ShiftLaw.mix u.r v.r)
    (fun p => u.q p.1) (fun p => v.q p.2) (fun _ => u.X) (fun _ => v.X)
    ha hb hg hy hy' hn
  rw [average u v (fun i j => PrivateComparison.sharedAt (u.q i) (v.q j) u.X v.X a g y),
    reverse u v (fun j i => PrivateComparison.sharedAt (v.q j) (u.q i) v.X u.X b g y),
    average u v (fun i j => PrivateComparison.gain (u.q i) (v.q j) u.X v.X a b),
    reverse u v (fun j i => PrivateComparison.gain (v.q j) (u.q i) v.X u.X b a)] at h
  simp only [TwoObservations.q,left_K,right_K] at h ⊢
  exact h

theorem integrated (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1/4 ≤ g)
    (hz : 0 ≤ z) (hz' : z ≤ Price.L g) (hn : 0 < (n : ℝ)) :
    0 ≤ u.gap v a b g + ∫ s in (0 : ℝ)..z, TwoObservations.q
      ((u.mul (√g)).profile hn) ((v.mul (√g)).profile hn) s := by
  have hy : 0 ≤ z / 2 := by positivity
  have hy' : z / 2 ≤ Price.L g / 2 := by gcongr
  have h := u.comparison v ha hb hg hy hy' hn
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact le_trans (mul_nonneg (by positivity)
    (add_nonneg (u.sharedMean_nonneg v hg hy hy') (v.sharedMean_nonneg u hg hy hy'))) h

theorem gap_nonneg (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1/4 ≤ g)
    (hg' : g ≤ 1) (hn : 0 < (n : ℝ)) : 0 ≤ u.gap v a b g := by
  have hL : 0 ≤ Price.L g := neg_nonneg.mpr (log_nonpos (by linarith) hg')
  simpa only [intervalIntegral.integral_same,add_zero] using
    u.integrated v ha hb hg le_rfl hL hn

/-- No integral remains at the central choice of correlation. -/
theorem shared_bound (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1/4 ≤ g)
    (hg' : g ≤ 1) (hn : 0 < (n : ℝ)) :
    2 / (n : ℝ) * (u.sharedMean v a g 0 + v.sharedMean u b g 0) ≤ u.gap v a b g := by
  have hL : 0 ≤ Price.L g := neg_nonneg.mpr (log_nonpos (by linarith) hg')
  simpa only [mul_zero,intervalIntegral.integral_same,add_zero] using
    u.comparison v ha hb hg le_rfl (div_nonneg hL (by norm_num)) hn

/-- Both observations include their own labels. The sum of the two mutual
informations in doubled units per coordinate is bounded by the gap. -/
theorem at_zero (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1/4 ≤ g)
    (hg' : g ≤ 1) (hn : 0 < (n : ℝ)) :
    let μ := SharedLabels.observed u v a g
    let ν := SharedLabels.observed v u b g
    2 / (n : ℝ) * ((klDiv μ (μ.fst.prod μ.snd)).toReal +
      (klDiv ν (ν.fst.prod ν.snd)).toReal) ≤ u.gap v a b g := by
  dsimp only
  rw [(SharedLabels.kl_observed_at u v a hg hg').2,
    (SharedLabels.kl_observed_at v u b hg hg').2]
  exact u.shared_bound v ha hb hg hg' hn

theorem shared_le (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1/4 ≤ g)
    (hg' : g ≤ 1) (hn : 0 < (n : ℝ)) :
    let μ := SharedLabels.observed u v a g
    2 / (n : ℝ) * (klDiv μ (μ.fst.prod μ.snd)).toReal ≤ u.gap v a b g :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    (by positivity)) (u.at_zero v ha hb hg hg' hn)

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n))

include e in
/-- The basis weights count directions per input coordinate. -/
theorem weight_sum (hn : 0 < (n : ℝ)) : (∑ _i : ι, 1 / (n:ℝ)) = 1 := by
  have hc : Fintype.card ι = n := by
    simpa [Space] using (Module.finrank_eq_card_basis e.toBasis).symm
  rw [sum_const,card_univ,hc,nsmul_eq_mul,mul_one_div,div_self hn.ne']

theorem trace_eq (hn : 0 < (n : ℝ)) :
    Subspace.trace (fun _ : ι => 1 / (n : ℝ))
      (fun s i => u.projected (exp s) (e i))
      (fun s i => v.projected (exp s) (e i)) =
      TwoObservations.q (u.profile hn) (v.profile hn) := by
  funext s
  rw [Subspace.trace,TwoObservations.q,u.profile_K hn (exp_pos s) e,
    v.profile_K hn (exp_pos s) e]
  simp only [mul_sub,mul_one,sum_sub_distrib,weight_sum e hn,← mul_sum,sum_add_distrib]
  ring

theorem trace_integrable (hn : 0 < (n : ℝ)) (z : ℝ) :
    IntervalIntegrable (Subspace.trace (fun _ : ι => 1 / (n : ℝ))
      (fun s i => u.projected (exp s) (e i))
      (fun s i => v.projected (exp s) (e i))) volume 0 z := by
  rw [u.trace_eq v e hn]
  exact (TwoObservations.integral_identity hn _ _ z).1

theorem trace_bound (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1/4 ≤ g)
    (hz : 0 ≤ z) (hz' : z ≤ Price.L g) (hn : 0 < (n : ℝ)) :
    let K := fun s i => (u.mul (√g)).projected (exp s) (e i)
    let J := fun s i => (v.mul (√g)).projected (exp s) (e i)
    let w := fun _ : ι => 1 / (n : ℝ)
    IntervalIntegrable (Subspace.trace w K J) volume 0 z ∧
      0 ≤ u.gap v a b g + ∫ s in (0 : ℝ)..z, Subspace.trace w K J s := by
  dsimp only
  refine ⟨trace_integrable _ _ e hn _,?_⟩
  rw [trace_eq _ _ e hn]
  exact u.integrated v ha hb hg hz hz' hn

end Letters.Sender
