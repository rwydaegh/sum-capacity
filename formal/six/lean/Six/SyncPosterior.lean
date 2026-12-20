import Six.SyncSquare
import Six.PosteriorEntropy
import Six.SplitInfo

/-! Conditional dependence of two independent finite inputs after one
Gaussian observation. We use both directions of the posterior KL bound,
including zero prior weights, and integrate against the true output law. -/
noncomputable section
namespace Six.Sync

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open Letters.ShiftLaw MeasureTheory Finset Real Six.Label
open scoped RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

def gamma (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n) : ℝ :=
  ∫ y, pdf (mix p q) (sumCenters x z) y * swapGap p q x z y

/-- Twice the interaction information, in the sign convention where
independent inputs can become dependent given the sum. -/
def interaction (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n) : ℝ :=
  2 * (entropy p x + entropy q z - entropy (mix p q) (sumCenters x z) -
    entropy p (0 : ι → Space n))

private theorem post_int (p : Law ι) (x : ι → Space n)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f) :
    Integrable (fun y => pdf p x y * f (post p x y)) := by
  let : IsProbabilityMeasure (output p x) := output_probability p x
  let Q : Space n → Law ι := fun y => ⟨post p x y, post_nonneg p x y, post_sum p x y⟩
  have hm : Measurable (fun y => (Q y).prob) := by
    have ha (i : ι) : Continuous (atom p x i) := by unfold atom Score.component; fun_prop
    have hd : Continuous (pdf p x) := continuous_finsetSum _ fun i _ => ha i
    exact (continuous_pi fun i => (ha i).div hd fun y => (pdf_pos _ _ _).ne').measurable
  exact (integrable_output p x _).mp
    (integrable_posterior (output p x) Q hm hf.continuousOn)

theorem integrable_swapGap (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n) :
    Integrable (fun y => pdf (mix p q) (sumCenters x z) y * swapGap p q x z y) := by
  exact post_int (mix p q) (sumCenters x z) (fun w =>
    ⟪∑ ij, w ij • x ij.1, ∑ ij, w ij • z ij.2⟫ -
      ∑ ij, w ij * ⟪x ij.1, z ij.2⟫) (by fun_prop)

private theorem cross_bound (p q : Law ι) (hs : ∀ i, q.prob i = 0 → p.prob i = 0) :
    disc p.prob ≤ -(∑ i, p.prob i * log (q.prob i)) := by
  have h (i : ι) : negMulLog (p.prob i) ≤
      -(p.prob i * log (q.prob i)) + (q.prob i - p.prob i) := by
    rcases (p.nonneg i).eq_or_lt with hz | hp
    · simpa only [← hz, negMulLog, neg_zero, zero_mul, zero_add, sub_zero] using q.nonneg i
    have hq := lt_of_le_of_ne (q.nonneg i) (fun h => hp.ne' (hs i h.symm))
    have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    rw [log_div hq.ne' hp.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at ht
    unfold negMulLog
    linarith
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_neg_distrib, sum_sub_distrib, q.total, p.total, sub_self,
    add_zero] at ht
  exact ht

private def first (w : Law (ι × κ)) : Law ι where
  prob i := ∑ j, w.prob (i,j)
  nonneg i := sum_nonneg fun _ _ => w.nonneg _
  total := by rw [← Fintype.sum_prod_type, w.total]

private def second (w : Law (ι × κ)) : Law κ where
  prob j := ∑ i, w.prob (i,j)
  nonneg j := sum_nonneg fun _ _ => w.nonneg _
  total := by rw [sum_comm, ← Fintype.sum_prod_type, w.total]

private theorem disc_mix (p : Law ι) (q : Law κ) :
    disc (mix p q).prob = disc p.prob + disc q.prob := by
  simp only [disc, mix, Fintype.sum_prod_type, negMulLog_mul, sum_add_distrib,
    ← mul_sum, ← sum_mul, p.total, q.total, one_mul]

private theorem separate (w : Law (ι × κ)) (f : ι → ℝ) (h : κ → ℝ) :
    (∑ ij, w.prob ij * (f ij.1 + h ij.2)) =
    (∑ ij, (mix (first w) (second w)).prob ij * (f ij.1 + h ij.2)) := by
  have he (v : Law (ι × κ)) : (∑ ij, v.prob ij * (f ij.1 + h ij.2)) =
      (∑ i, (first v).prob i * f i) + ∑ j, (second v).prob j * h j := by
    simp only [Fintype.sum_prod_type, first, second, mul_add, sum_add_distrib, sum_mul]
    rw [sum_comm (f := fun i j => v.prob (i,j)*h j)]
  rw [he, he]
  have ha (p : Law ι) (q : Law κ) (i : ι) : (first (mix p q)).prob i = p.prob i := by
    simp only [first, mix, ← mul_sum, q.total, mul_one]
  have hb (p : Law ι) (q : Law κ) (j : κ) : (second (mix p q)).prob j = q.prob j := by
    simp only [second, mix, ← sum_mul, p.total, one_mul]
  simp only [ha, hb]

private theorem split_cost (w : Law (ι × κ)) (f : ι → ℝ) (h : κ → ℝ)
    (c : ι × κ → ℝ) (hs : ∀ ij, w.prob ij = 0 ↔
      (mix (first w) (second w)).prob ij = 0)
    (hl : ∀ ij, w.prob ij ≠ 0 → log (w.prob ij) = f ij.1 + h ij.2 - c ij) :
    let v := mix (first w) (second w)
    let d := disc (first w).prob + disc (second w).prob - disc w.prob
    0 ≤ d ∧ d ≤ (∑ ij, v.prob ij * c ij) - ∑ ij, w.prob ij * c ij := by
  intro v d
  have hd : d = disc v.prob - disc w.prob := by unfold v; rw [disc_mix]
  have he (r : Law (ι × κ)) (hr : ∀ ij, v.prob ij = 0 → r.prob ij = 0) :
      ∑ ij, r.prob ij * log (v.prob ij) =
      ∑ ij, r.prob ij * (log ((first w).prob ij.1) + log ((second w).prob ij.2)) := by
    refine sum_congr rfl fun ij _ => ?_
    by_cases hz : v.prob ij = 0
    · simp [hr _ hz]
    have hn : (first w).prob ij.1 * (second w).prob ij.2 ≠ 0 := hz
    exact congrArg (r.prob ij * ·)
      (log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn))
  have hc : (∑ ij, w.prob ij * log (v.prob ij)) =
      (∑ ij, v.prob ij * log (v.prob ij)) := by
    rw [he w (fun ij => (hs ij).mpr), he v (fun _ => id)]
    exact separate w (fun i => log ((first w).prob i)) (fun j => log ((second w).prob j))
  have hd' (r : Law (ι × κ)) :
      -(∑ ij, r.prob ij * log (r.prob ij)) = disc r.prob := by
    simp only [disc, negMulLog, neg_mul, sum_neg_distrib]
  rw [hd]
  constructor
  · have hb := cross_bound w v fun ij => (hs ij).mpr
    rw [hc, hd'] at hb
    exact sub_nonneg.mpr hb
  have hu (r : Law (ι × κ)) (hr : ∀ ij, w.prob ij = 0 → r.prob ij = 0) :
      (∑ ij, r.prob ij * log (w.prob ij)) =
      (∑ ij, r.prob ij * (f ij.1 + h ij.2)) - ∑ ij, r.prob ij * c ij := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ij _ => ?_
    by_cases hz : w.prob ij = 0
    · simp [hr _ hz]
    rw [hl _ hz, mul_sub]
  have hb := cross_bound v w fun ij => (hs ij).mp
  rw [hu v (fun ij => (hs ij).mp), ← separate w f h] at hb
  have hw := hd' w
  rw [hu w (fun _ => id)] at hw
  linarith only [hb, hw]

private def posteriorLaw (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (y : Space n) : Law (ι × κ) :=
  ⟨post (mix p q) (sumCenters x z) y, post_nonneg _ _ _, post_sum _ _ _⟩

private def reveal₁ [DecidableEq ι] (p : Law ι) (q : Law κ) : Split (mix p q) ι where
  weight := p
  post i :=
    { prob := fun ij => if ij.1 = i then q.prob ij.2 else 0
      nonneg := fun ij => by split; exact q.nonneg _; exact le_rfl
      total := by simp [Fintype.sum_prod_type, q.total] }
  mix ij := by simp [mix]

private def reveal₂ [DecidableEq κ] (p : Law ι) (q : Law κ) : Split (mix p q) κ where
  weight := q
  post j :=
    { prob := fun ij => if ij.2 = j then p.prob ij.1 else 0
      nonneg := fun ij => by split; exact p.nonneg _; exact le_rfl
      total := by simp [Fintype.sum_prod_type, p.total] }
  mix ij := by simp [mix, mul_comm]

variable (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)

private theorem post_fst_pdf [DecidableEq ι] (i : ι) (y : Space n) :
    pdf ((reveal₁ p q).post i) (sumCenters x z) y = pdf q z (y - x i) := by
  change (∑ ij, atom ((reveal₁ p q).post i) (sumCenters x z) ij y) =
    ∑ j, atom q z j (y - x i)
  simp [GaussianBlock.atom_eq, Fintype.sum_prod_type, reveal₁, sumCenters, ite_mul,
    ← sub_sub]

private theorem post_snd_pdf [DecidableEq κ] (j : κ) (y : Space n) :
    pdf ((reveal₂ p q).post j) (sumCenters x z) y = pdf p x (y - z j) := by
  change (∑ ij, atom ((reveal₂ p q).post j) (sumCenters x z) ij y) =
    ∑ i, atom p x i (y - z j)
  simp [GaussianBlock.atom_eq, Fintype.sum_prod_type, reveal₂, sumCenters, ite_mul,
    add_comm (x _) (z _), ← sub_sub]

private theorem first_prob (y : Space n) (i : ι) :
    (first (posteriorLaw p q x z y)).prob i =
      p.prob i * pdf q z (y - x i) / pdf (mix p q) (sumCenters x z) y := by
  change (∑ j, atom (mix p q) (sumCenters x z) (i,j) y / _) = _
  rw [← sum_div]
  conv_rhs => rw [show pdf q z (y - x i) = ∑ j, atom q z j (y - x i) from rfl, mul_sum]
  simp only [GaussianBlock.atom_eq, mix, sumCenters, ← sub_sub, mul_assoc]

private theorem second_prob (y : Space n) (j : κ) :
    (second (posteriorLaw p q x z y)).prob j =
      q.prob j * pdf p x (y - z j) / pdf (mix p q) (sumCenters x z) y := by
  change (∑ i, atom (mix p q) (sumCenters x z) (i,j) y / _) = _
  rw [← sum_div]
  conv_rhs => rw [show pdf p x (y - z j) = ∑ i, atom p x i (y - z j) from rfl, mul_sum]
  simp only [GaussianBlock.atom_eq, mix, sumCenters, add_comm (x _) (z _),
    ← sub_sub, mul_assoc, mul_left_comm _ (q.prob j)]

private theorem first_disc [DecidableEq ι] :
    disc p.prob -
      (∫ y, pdf (mix p q) (sumCenters x z) y * disc (first (posteriorLaw p q x z y)).prob) =
      entropy (mix p q) (sumCenters x z) - entropy q z := by
  have he (y : Space n) :
      (Resample.kernel (reveal₁ p q) (sumCenters x z) y).prob =
      (first (posteriorLaw p q x z y)).prob := by
    funext i
    rw [first_prob, ← post_fst_pdf p q x z i y]
    rfl
  have hh (i : ι) :
      entropy ((reveal₁ p q).post i) (sumCenters x z) = entropy q z := by
    simp only [entropy, Entropy.loss, post_fst_pdf]
    exact integral_sub_right_eq_self (fun y => pdf q z y * Entropy.loss q z y) (x i)
  have hk := kernel_disc (reveal₁ p q) (sumCenters x z)
  simp only [he, Split.outputInfo, gaussian_eq, hh, ← sum_mul,
    Law.total, one_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hk
  exact hk

private theorem second_disc [DecidableEq κ] :
    disc q.prob -
      (∫ y, pdf (mix p q) (sumCenters x z) y * disc (second (posteriorLaw p q x z y)).prob) =
      entropy (mix p q) (sumCenters x z) - entropy p x := by
  have he (y : Space n) :
      (Resample.kernel (reveal₂ p q) (sumCenters x z) y).prob =
      (second (posteriorLaw p q x z y)).prob := by
    funext j
    rw [second_prob, ← post_snd_pdf p q x z j y]
    rfl
  have hh (j : κ) :
      entropy ((reveal₂ p q).post j) (sumCenters x z) = entropy p x := by
    simp only [entropy, Entropy.loss, post_snd_pdf]
    exact integral_sub_right_eq_self (fun y => pdf p x y * Entropy.loss p x y) (z j)
  have hk := kernel_disc (reveal₂ p q) (sumCenters x z)
  simp only [he, Split.outputInfo, gaussian_eq, hh, ← sum_mul,
    Law.total, one_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hk
  exact hk

private def depend (w : Law (ι × κ)) :=
  disc (first w).prob + disc (second w).prob - disc w.prob

private theorem product_inner (w : Law (ι × κ)) :
    (∑ ij, (mix (first w) (second w)).prob ij * ⟪x ij.1, z ij.2⟫) =
      ⟪∑ ij, w.prob ij • x ij.1, ∑ ij, w.prob ij • z ij.2⟫ := by
  have hx : (∑ ij, w.prob ij • x ij.1) = ∑ i, (first w).prob i • x i := by
    simp only [first, Fintype.sum_prod_type, sum_smul]
  have hz : (∑ ij, w.prob ij • z ij.2) = ∑ j, (second w).prob j • z j := by
    simp only [second, Fintype.sum_prod_type, sum_smul]
    exact sum_comm
  rw [hx, hz, Fintype.sum_prod_type, sum_inner]
  simp only [real_inner_smul_left, inner_sum, real_inner_smul_right,
    mix, mul_assoc, mul_left_comm ((second w).prob _)]

private theorem posterior_support (y : Space n) (ij : ι × κ) :
    (posteriorLaw p q x z y).prob ij = 0 ↔
      p.prob ij.1 = 0 ∨ q.prob ij.2 = 0 := by
  change atom (mix p q) (sumCenters x z) ij y / pdf (mix p q) (sumCenters x z) y = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (pdf_pos _ _ _).ne', GaussianBlock.atom_eq,
    mul_eq_zero, or_iff_left (GaussianList.pdf_pos one_pos _).ne']
  exact mul_eq_zero

/-- No moment or centering assumptions enter the pointwise comparison. -/
private theorem pointwise (y : Space n) :
    0 ≤ depend (posteriorLaw p q x z y) ∧
      depend (posteriorLaw p q x z y) ≤ swapGap p q x z y := by
  let w := posteriorLaw p q x z y
  let L := GaussianList.mass (Space n) 1
  let R := pdf (mix p q) (sumCenters x z) y
  let f := fun i => log (p.prob i) - log L - log R - ‖y-x i‖^2 / 2
  let h := fun j => log (q.prob j) + ⟪y,z j⟫ - ‖z j‖^2 / 2
  let c := fun ij : ι × κ => ⟪x ij.1, z ij.2⟫
  have hs (ij : ι × κ) : w.prob ij = 0 ↔
      (mix (first w) (second w)).prob ij = 0 := by
    change w.prob ij = 0 ↔ (first w).prob ij.1 * (second w).prob ij.2 = 0
    simp only [w, first_prob, second_prob, posterior_support,
      mul_eq_zero, div_eq_zero_iff, (pdf_pos _ _ _).ne', or_false]
  have hl (ij : ι × κ) (hw : w.prob ij ≠ 0) :
      log (w.prob ij) = f ij.1 + h ij.2 - c ij := by
    have hu := mt (posterior_support p q x z y ij).mpr hw
    have hp : p.prob ij.1 ≠ 0 := fun h => hu (Or.inl h)
    have hq : q.prob ij.2 ≠ 0 := fun h => hu (Or.inr h)
    have hL : L ≠ 0 := by unfold L GaussianList.mass; positivity
    have hR : R ≠ 0 := (pdf_pos _ _ _).ne'
    have hw' : w.prob ij = (p.prob ij.1 * q.prob ij.2) *
        GaussianList.pdf 1 (y - (x ij.1 + z ij.2)) / R := by
      change atom (mix p q) (sumCenters x z) ij y / R = _
      rw [GaussianBlock.atom_eq]
      rfl
    rw [hw', log_div (mul_ne_zero (mul_ne_zero hp hq)
        (GaussianList.pdf_pos one_pos _).ne') hR,
      log_mul (mul_ne_zero hp hq) (GaussianList.pdf_pos one_pos _).ne',
      log_mul hp hq, GaussianList.pdf, log_div (exp_pos _).ne' hL, log_exp,
      show y - (x ij.1 + z ij.2) = y - x ij.1 - z ij.2 by abel,
      norm_sub_sq_real, inner_sub_left]
    unfold f h c L
    ring
  have ht := split_cost w f h c hs hl
  dsimp only [c] at ht
  rw [product_inner x z w] at ht
  exact ht

private theorem integrate_depend :
    let r := mix p q
    let u := sumCenters x z
    let F := fun y => pdf r u y * depend (posteriorLaw p q x z y)
    Integrable F ∧ interaction p q x z = 2 * ∫ y, F y := by
  classical
  intro r u F
  have ha : Integrable (fun y => pdf r u y * disc (first (posteriorLaw p q x z y)).prob) :=
    post_int r u (fun w => disc (fun i => ∑ j, w (i,j)))
      (continuous_disc.comp (by fun_prop))
  have hb : Integrable (fun y => pdf r u y * disc (second (posteriorLaw p q x z y)).prob) :=
    post_int r u (fun w => disc (fun j => ∑ i, w (i,j)))
      (continuous_disc.comp (by fun_prop))
  have hc := posterior_disc_int r u
  have hf : F = fun y => pdf r u y * disc (first (posteriorLaw p q x z y)).prob +
      pdf r u y * disc (second (posteriorLaw p q x z y)).prob -
      pdf r u y * disc (post r u y) := by
    funext y
    rw [show F y = pdf r u y *
      depend (posteriorLaw p q x z y) from rfl, depend, mul_sub, mul_add]
    rfl
  rw [hf]
  refine ⟨(ha.add hb).sub hc, ?_⟩
  rw [integral_sub (ha.fun_add hb) hc, integral_add ha hb]
  have hd := posterior_disc (mix p q) (sumCenters x z)
  rw [disc_mix, gaussian_zero, gaussian_eq] at hd
  have h0 := gaussian_zero (E := Space n) p
  rw [gaussian_eq] at h0
  unfold interaction
  dsimp only [r, u]
  change entropy p (0 : ι → Space n) = _ at h0
  linarith only [first_disc p q x z, second_disc p q x z, hd, h0]

/-- Posterior information of two independent inputs after adding
standard Gaussian noise. Subtracting the conditional cross moment in
gamma makes the bound valid even for noncentered inputs. -/
theorem posterior :
    0 ≤ interaction p q x z ∧ interaction p q x z ≤ 2 * gamma p q x z := by
  obtain ⟨hi, he⟩ := integrate_depend p q x z
  rw [he]
  constructor
  · exact mul_nonneg zero_le_two (integral_nonneg fun y =>
      mul_nonneg (pdf_pos _ _ _).le (pointwise p q x z y).1)
  exact mul_le_mul_of_nonneg_left (integral_mono hi (integrable_swapGap p q x z)
    (fun y => mul_le_mul_of_nonneg_left (pointwise p q x z y).2 (pdf_pos _ _ _).le))
      zero_le_two

/-- If either input is centered, the integrated cross term is the
expected inner product of the posterior means. -/
theorem gamma_centered (hx : ∑ i, p.prob i • x i = 0) :
    let r := mix p q
    let u := sumCenters x z
    gamma p q x z =
      ∫ y, pdf r u y *
        ⟪mean r u y (fun ij => x ij.1), mean r u y (fun ij => z ij.2)⟫ := by
  intro r u
  let c := fun ij : ι × κ => ⟪x ij.1, z ij.2⟫
  let f := fun y => pdf r u y * ∑ ij, post r u y ij * c ij
  have hf : Integrable f := post_int r u (fun w => ∑ ij, w ij * c ij) (by fun_prop)
  have he : (∫ y, f y) = 0 := by
    simp only [f, mul_sum, ← mul_assoc, pdf_post]
    rw [integral_finsetSum _ (fun ij _ => (integrable_atom r u ij).mul_const _)]
    simp only [integral_mul_const, integral_atom, Fintype.sum_prod_type, c, r, mix]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp only [mul_assoc, mul_left_comm _ (q.prob j), ← mul_sum]
    simp only [← real_inner_smul_left, ← sum_inner, hx, inner_zero_left, mul_zero]
  let d := fun y => pdf r u y * swapGap p q x z y
  have hadd (y : Space n) : d y + f y = pdf r u y *
      ⟪mean r u y (fun ij => x ij.1), mean r u y (fun ij => z ij.2)⟫ := by
    dsimp only [d, f, swapGap, r, u, c]
    rw [← mul_add, sub_add_cancel]
  have hid : Integrable d := integrable_swapGap p q x z
  simp_rw [← hadd]
  rw [integral_add hid hf, he, add_zero]
  rfl

/-- In the normalization of the entropy bounds on the operational
words, no noise constant remains. -/
theorem posterior_words (a b : Word n) :
    let I := a.H 1 + b.H 1 - (a.join b 1).H 1
    0 ≤ I ∧ I ≤ 2 * gamma a.p b.p a.X b.X := by
  intro I
  have h0 := gaussian_zero (E := Space n) a.p
  rw [gaussian_eq] at h0
  simp only [Space, finrank_euclideanSpace_fin] at h0
  have he : I = interaction a.p b.p a.X b.X := by
    dsimp only [I]
    rw [Word.H_one, Word.H_one, Word.H_one]
    have hj : entropy (a.join b 1).p (a.join b 1).X =
        entropy (mix a.p b.p) (sumCenters a.X b.X) := by
      change entropy (mix a.p b.p) (fun ij => a.X ij.1 + (1:ℝ) • b.X ij.2) = _
      simp only [one_smul]
      rfl
    rw [hj, interaction]
    change entropy a.p (0 : a.I → Space n) = _ at h0
    linarith only [h0]
  rw [he]
  exact posterior _ _ _ _

/-- For synchronized coefficients the rate-weighted loss controls
the full interaction information, even if some rates are zero. -/
theorem gamma_le_loss (h s r : Fin n → ℝ) (C : ℝ)
    (hm : ∀ k, r k*(s k-h k)^2 = C) (hr : ∀ k, 0 ≤ r k) :
    C * gamma p q x z ≤ loss p q x z h s r C := by
  rw [gamma, ← integral_const_mul]
  refine integral_mono ((integrable_swapGap p q x z).const_mul C)
    (integrable_loss p q x z h s r C hm) ?_
  intro y
  dsimp only
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sum_nonneg fun k _ =>
    mul_nonneg (hr k) (sq_nonneg _))) (pdf_pos _ _ _).le

theorem interaction_le_loss (h s r : Fin n → ℝ) (C : ℝ)
    (hm : ∀ k, r k*(s k-h k)^2 = C) (hr : ∀ k, 0 ≤ r k) (hc : 0 ≤ C) :
    C * interaction p q x z ≤ 2 * loss p q x z h s r C := by
  refine (mul_le_mul_of_nonneg_left (posterior p q x z).2 hc).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gamma_le_loss p q x z h s r C hm hr) zero_le_two

end Six.Sync
