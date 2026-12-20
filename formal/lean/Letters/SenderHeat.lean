import Letters.SenderFisher
import Letters.SenderChannel
import Letters.SenderMonotone
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Entropy as a function of the physical noise variance. The active
directions pay a linear cost and the remaining directions a logarithmic cost. -/
noncomputable section

namespace Letters

open Real MeasureTheory Entropy Channel Finset Set Filter
open scoped RealInnerProductSpace Topology

namespace ShiftLaw

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem scaledEntropy_information (q : Law ι) (x : ι → E) {t : ℝ} (ht : 0 < t) :
    scaledEntropy (√t) q x = InformationDerivative.information q x t⁻¹ +
      entropy q (0 : ι → E) + ((Module.finrank ℝ E : ℝ) / 2) * log t := by
  rw [scaledEntropy_eq (sqrt_pos.mpr ht), InformationDerivative.information, sqrt_inv,
    log_sqrt ht.le, sub_add_cancel]
  congr 1
  ring

/-- De Bruijn's identity in physical units, before division by the dimension. -/
theorem scaledEntropy_derivative (q : Law ι) (x : ι → E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun v => scaledEntropy (√v) q x) (scaledFisher (√t) q x / 2) t := by
  have hd := (InformationDerivative.information_derivative q x (inv_pos.mpr ht)).comp t
    (hasDerivAt_inv ht.ne')
  have hh := (hd.add_const (entropy q (0 : ι → E))).add
    ((Real.hasDerivAt_log ht.ne').const_mul ((Module.finrank ℝ E : ℝ) / 2))
  have he : (fun v => scaledEntropy (√v) q x) =ᶠ[𝓝 t]
      fun v => InformationDerivative.information q x v⁻¹ + entropy q (0 : ι → E) +
        ((Module.finrank ℝ E : ℝ) / 2) * log v := by
    filter_upwards [lt_mem_nhds ht] with v hv
    exact scaledEntropy_information q x hv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [scaledFisher_eq (sqrt_pos.mpr ht), sq_sqrt ht.le]
  rw [sqrt_inv] at hh
  convert! hh using 1
  unfold units
  change fisher q ((√t)⁻¹ • x) / t / 2 = _
  field_simp
  ring


theorem scaledEntropy_mono (q : Law ι) (x : ι → E) :
    MonotoneOn (fun v => scaledEntropy (√v) q x) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) ?_ ?_ ?_
  · exact fun v hv => (scaledEntropy_derivative q x hv).continuousAt.continuousWithinAt
  · exact fun v hv => (scaledEntropy_derivative q x (interior_subset hv)).differentiableAt.differentiableWithinAt
  · intro v hv
    have h : 0 < v := interior_subset hv
    rw [(scaledEntropy_derivative q x h).deriv, scaledFisher_eq (sqrt_pos.mpr h)]
    exact div_nonneg (div_nonneg (fisher_nonneg _ _) (sq_nonneg _)) (by norm_num)

/-- A positive dilation changes the entropy by the log Jacobian. -/
theorem scaledEntropy_smul (q : Law ι) (x : ι → E) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    scaledEntropy (c * s) q (c • x) =
      scaledEntropy s q x + (Module.finrank ℝ E : ℝ) * log c := by
  have he : units (c * s) (c • x) = units s x := by
    funext i
    simp only [units, Pi.smul_apply, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  rw [scaledEntropy_eq (mul_pos hc hs), scaledEntropy_eq hs, he, log_mul hc.ne' hs.ne']
  ring

/-- Increase unit noise to variance a/g before rescaling by √g. -/
theorem scaledEntropy_rescale (q : Law ι) (x : ι → E) {g a : ℝ} (hg : 0 < g) (ha : g ≤ a) :
    scaledEntropy 1 q x ≤
      scaledEntropy (√a) q (√g • x) - (Module.finrank ℝ E : ℝ) * log g / 2 := by
  have h : 1 ≤ a / g := (one_le_div hg).mpr ha
  have ht := zero_lt_one.trans_le h
  have hm := scaledEntropy_mono q x (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr ht) h
  have he := scaledEntropy_smul q x (sqrt_pos.mpr ht) (sqrt_pos.mpr hg)
  rw [← sqrt_mul hg.le, mul_div_cancel₀ _ hg.ne', log_sqrt hg.le] at he
  simp only [sqrt_one] at hm
  linarith only [hm, he]


theorem scaledEntropy_one (q : Law ι) (x : ι → E) :
    scaledEntropy 1 q x = entropy q x := by
  rw [scaledEntropy_eq zero_lt_one, log_one, mul_zero, add_zero,
    show units 1 x = x by funext i; simp [units]]

theorem scaledEntropy_swap {κ : Type*} [Fintype κ] (p : Law ι) (q : Law κ)
    (x : ι × κ → E) (s : ℝ) :
    scaledEntropy s (mix p q) x = scaledEntropy s (mix q p) (x ∘ Prod.swap) := by
  have he (y : E) : scaledPdf s (mix p q) x y =
      scaledPdf s (mix q p) (x ∘ Prod.swap) y := by
    unfold scaledPdf Entropy.pdf Score.density
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp only [units, Function.comp_apply, Prod.swap_prod_mk, weight, mix,
      mul_comm (p.prob i) (q.prob j)]
  simp only [scaledEntropy, he]

end ShiftLaw

namespace Sender

variable {n : ℕ} (u : Sender n) {t : ℝ}

/-- Conditional differential entropy in nats, without normalization by n. -/
def heatEntropy (t : ℝ) := ∑ w, u.r.prob w * ShiftLaw.scaledEntropy (√t) (u.q w) u.X

theorem heatEntropy_derivative {ι : Type*} [Fintype ι] (ht : 0 < t)
    (b : OrthonormalBasis ι ℝ (Space n)) :
    HasDerivAt u.heatEntropy ((∑ i, u.projected t (b i)) / 2) t := by
  rw [u.projected_sum ht b]
  simp only [sum_div, mul_div_assoc]
  exact HasDerivAt.fun_sum fun w _ =>
    (ShiftLaw.scaledEntropy_derivative (u.q w) u.X ht).const_mul _


theorem heatEntropy_one :
    u.heatEntropy 1 = ∑ w, u.r.prob w * entropy (u.q w) u.X := by
  simp only [heatEntropy, sqrt_one, ShiftLaw.scaledEntropy_eq zero_lt_one, log_one, mul_zero,
    add_zero, show ShiftLaw.units 1 u.X = u.X by ext i; simp [ShiftLaw.units]]

theorem heatEntropy_mono : MonotoneOn u.heatEntropy (Ioi 0) := by
  intro a ha b hb hab
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (ShiftLaw.scaledEntropy_mono (u.q w) u.X ha hb hab) (u.r.nonneg w)

/-- Subtract the logarithmic payment first, and then apply the mean
value theorem to the remaining entropy function. -/
theorem heatEntropy_cost_of_trace {a c J k : ℝ} (hc : 0 < c) (ha : c ≤ a)
    (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (htrace : ∀ t ∈ Icc c a, ∑ i, u.projected t (b i) ≤ J + k / t) :
    2 * (u.heatEntropy a - u.heatEntropy c) ≤ k * (log a - log c) + (a - c) * J := by
  let G := fun v => 2 * u.heatEntropy v - k * log v
  have hd (v : ℝ) (hv : v ∈ Icc c a) :
      HasDerivAt G (2 * ((∑ i, u.projected v (b i)) / 2) - k * v⁻¹) v := by
    have hp := hc.trans_le hv.1
    exact ((u.heatEntropy_derivative hp b).const_mul 2).sub
      ((Real.hasDerivAt_log hp.ne').const_mul k)
  have he : G a - G c ≤ J * (a - c) := by
    refine (convex_Icc c a).image_sub_le_mul_sub_of_deriv_le
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      ?_ c (left_mem_Icc.mpr ha) a (right_mem_Icc.mpr ha) ha
    intro v hv
    rw [(hd v (interior_subset hv)).deriv]
    have h := htrace v (interior_subset hv)
    rw [div_eq_mul_inv] at h
    linarith only [h]
  unfold G at he
  linarith only [he]



/-- The selected coordinates pay at most their Fisher trace at variance
one. Each remaining coordinate pays at most the scalar Gaussian cost. -/
theorem heatEntropy_cost (ht : 1 ≤ t) (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (s : Finset (Fin n)) :
    2 / (n : ℝ) * (u.heatEntropy t - u.heatEntropy 1) ≤
      ((n - s.card : ℕ) : ℝ) / n * log t +
        (t - 1) * ((∑ i ∈ s, u.projected 1 (e i)) / n) := by
  let k := ((n - s.card : ℕ) : ℝ)
  let J := ∑ i ∈ s, u.projected 1 (e i)
  have htrace (v : ℝ) (hv : v ∈ Icc 1 t) :
      ∑ i, u.projected v (e i) ≤ J + k / v := by
    have hp := zero_lt_one.trans_le hv.1
    rw [← sum_add_sum_compl s]
    refine add_le_add (sum_le_sum fun i _ => u.projected_antitone zero_lt_one hv.1 _) ?_
    have h : (∑ i ∈ sᶜ, (1 : ℝ) / v) = k / v := by
      rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, ← mul_div_assoc, mul_one]
    rw [← h]
    refine sum_le_sum fun i _ => ?_
    simpa only [e.orthonormal.1 i, one_pow] using u.projected_le hp (e i)
  have h := u.heatEntropy_cost_of_trace zero_lt_one ht e htrace
  rw [log_one, sub_zero] at h
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  unfold k J
  ring

variable (v : Sender n) {a b g : ℝ}

theorem residual_heat (hg : 0 < g) (hb : b^2 = g) :
    u.residual b = (u.mul (√g)).heatEntropy 1 := by
  rw [heatEntropy_one]
  exact sum_congr rfl fun w _ => congrArg (u.r.prob w * ·)
    (PrivateComparison.scalar_entropy (u.q w) u.X (hb.trans (sq_sqrt hg.le).symm))

/-- The extra observation noise has variance t/g on the original output.
The positive dilation removes one half of log g per coordinate in nats. -/
theorem common_heat_le (hg : 0 < g) (ht : g ≤ t) (a : ℝ) :
    u.common v a ≤ (u.mul (√g)).heatEntropy t +
      (∑ w, u.r.prob w * ShiftLaw.scaledInfo (√t) v.marginal (u.q w)
        (√g • u.X) ((√g * a) • v.X)) - (n : ℝ) * log g / 2 := by
  let z := fun i : u.I × v.I => u.X i.1 + a • v.X i.2
  have he : (√g • z) ∘ Prod.swap = ShiftLaw.clouds (√g • u.X) ((√g * a) • v.X) 1 := by
    funext i
    simp only [z, Function.comp_apply, Pi.smul_apply, Prod.fst_swap, Prod.snd_swap,
      smul_add, smul_smul, ShiftLaw.clouds, one_mul]
  have hw (w : u.W) :
      entropy (ShiftLaw.mix (u.q w) v.marginal) z ≤
        ShiftLaw.scaledEntropy (√t) (u.q w) (√g • u.X) +
        ShiftLaw.scaledInfo (√t) v.marginal (u.q w) (√g • u.X) ((√g * a) • v.X) -
        (n : ℝ) * log g / 2 := by
    have h := ShiftLaw.scaledEntropy_rescale (ShiftLaw.mix (u.q w) v.marginal) z hg ht
    rw [ShiftLaw.scaledEntropy_one, ShiftLaw.scaledEntropy_swap, he] at h
    simp only [Space, finrank_euclideanSpace_fin] at h
    rw [ShiftLaw.scaledInfo_entropy (sqrt_pos.mpr (hg.trans_le ht)), add_sub_cancel]
    exact h
  have hh := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_left (hw w) (u.r.nonneg w))
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, u.r.total, one_mul] at hh
  exact hh


/-- The first reduction of the common-message term, before splitting the
remaining information between complementary subspaces. Only b² = g is
needed for the sign of the desired user's cross coefficient. -/
theorem commonTerm_heat_le (hn : 0 < n) (hg : 0 < g) (hg' : g ≤ 1) (hb : b^2 = g)
    (ht : 1 ≤ t) (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n)) :
    u.commonTerm v a b ≤ Price.L g + ((n - s.card : ℕ) : ℝ) / n * log t +
      (t - 1) * ((∑ i ∈ s, (u.mul (√g)).projected 1 (e i)) / n) +
      2 / (n : ℝ) * (∑ w, u.r.prob w * ShiftLaw.scaledInfo (√t) v.marginal (u.q w)
        (√g • u.X) ((√g * a) • v.X)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh := (u.mul (√g)).heatEntropy_cost ht e s
  have hu := mul_le_mul_of_nonneg_left (u.common_heat_le v hg (hg'.trans ht) a)
    (show 0 ≤ 2 / (n : ℝ) by positivity)
  have he : 2 / (n : ℝ) * ((n : ℝ) * log g / 2) = log g := by field_simp
  rw [commonTerm, u.residual_heat hg hb, Price.L]
  linarith only [hh, hu, he]

end Sender

end Letters
