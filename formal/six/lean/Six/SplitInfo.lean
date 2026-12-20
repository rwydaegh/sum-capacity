import Six.Label
import Six.Operational

/-! Conditional energies, Gaussian divergences and information costs for
finite random labels. Every class is a centered word. The class laws
include the original index, even for coincident input points. -/
noncomputable section
namespace Six.Word
open Letters Letters.Channel Six.Label Real

variable {n : ℕ} (x y : Word n) {α β : Type} [Fintype α] [Fintype β]

def μ (s : Split x.p α) (u : α) : Space n :=
  ∑ i, (s.post u).prob i • x.X i

def fiber (s : Split x.p α) (u : α) : Word n where
  I := x.I
  p := s.post u
  X i := x.X i - x.μ s u
  centered := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      (s.post u).total, one_smul, μ, sub_self]

def err (s : Split x.p α) (q : ℝ) : ℝ :=
  (∑ u, s.weight.prob u * (x.fiber s u).energy) - n*q

def condD (s : Split x.p α) (t q : ℝ) : ℝ :=
  ∑ u, s.weight.prob u * (x.fiber s u).D t (t+q)

def pairD (s : Split x.p α) (t : Split y.p β) (a g q : ℝ) : ℝ :=
  ∑ u, s.weight.prob u * ∑ v, t.weight.prob v *
    ((x.fiber s u).join (y.fiber t v) a).D g (q+g*(1+q))

def ell (s : Split x.p α) (t : Split x.p β) : ℝ :=
  x.err t 0 - x.err s 0

end Six.Word

namespace Six.Label
open Letters Letters.Entropy Real MeasureTheory Finset

variable {ι : Type} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem entropy_sub (p : Law ι) (x : ι → E) (m : E) :
    entropy p (fun i => x i - m) = entropy p x := by
  have he (y : E) : pdf p (fun i => x i - m) y = pdf p x (y - -m) := by
    simp only [Entropy.pdf, Score.density, Score.component,
      show ∀ i, y - (x i - m) = y - -m - x i from fun i => by abel]
  simp only [entropy, loss, he]
  exact integral_sub_right_eq_self (fun y => pdf p x y * loss p x y) (-m)

end Six.Label

namespace Six.Word
open Letters Letters.Channel Six.Label Real Finset

variable {n : ℕ} (x y : Word n) {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

private theorem H_fiber (s : Split x.p α) (u : α) {t : ℝ} (ht : 0 < t) :
    (x.fiber s u).H t =
      2 * Entropy.entropy (s.post u) (ShiftLaw.units (√t) x.X) +
        n * log t - n * (1 + log (2 * π)) := by
  rw [H_eq _ ht]
  have h : ShiftLaw.units (√t) (x.fiber s u).X =
      fun i : x.I => ShiftLaw.units (√t) x.X i - (√t)⁻¹ • x.μ s u := by
    funext i
    exact smul_sub _ _ _
  rw [h]
  exact congrArg (fun z => 2 * z + n * log t - n * (1 + log (2 * π)))
    (entropy_sub (s.post u) (ShiftLaw.units (√t) x.X) ((√t)⁻¹ • x.μ s u))

theorem H_split (s : Split x.p α) {t : ℝ} (ht : 0 < t) :
    x.H t = (∑ u, s.weight.prob u * (x.fiber s u).H t) +
      s.outputInfo (ShiftLaw.units (√t) x.X) := by
  rw [x.H_eq ht]
  simp only [x.H_fiber s _ ht, Split.outputInfo, gaussian_eq, mul_add, mul_sub,
    sum_sub_distrib, sum_add_distrib, ← sum_mul, s.weight.total, one_mul,
    mul_left_comm _ (2:ℝ), ← mul_sum]
  ring

theorem H_post (s : Split x.p α) {t q : ℝ} (hc : 0 < t+q) :
    (∑ u, s.weight.prob u * (x.fiber s u).H t) =
       n * log (t+q) + x.err s q / (t+q) - x.condD s t q := by
  have h (u : α) :
      (x.fiber s u).H t = n * log (t+q) +
        ((x.fiber s u).energy - n*q)/(t+q) - (x.fiber s u).D t (t+q) := by
    unfold D
    field_simp
    ring
  simp only [h, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    s.weight.total, one_mul, ← mul_div_assoc, ← sum_div, err, condD]

/-- Clean entropy identity for both high-power comparisons. -/
theorem H_own (s : Split x.p α) {q : ℝ} (hc : 0 < 1+q) :
    x.H 1 = n * log (1+q) + x.err s q / (1+q) - x.condD s 1 q +
      s.outputInfo x.X := by
  rw [x.H_split s one_pos, x.H_post s hc, sqrt_one, show ShiftLaw.units 1 x.X = x.X by
    funext i; simp [ShiftLaw.units]]

end Six.Word

namespace Six.Label
open Letters Letters.Entropy Real MeasureTheory Finset
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

/-- Pointwise Jensen gap of the label densities. -/
private def gap (w : Law α) (f : α → ℝ) :=
  negMulLog (∑ u, w.prob u * f u) - ∑ u, w.prob u * negMulLog (f u)

private theorem gap_mul (w : Law α) (c : ℝ) (f : α → ℝ) :
    gap w (fun u => c*f u) = c * gap w f := by
  have he : ∑ u, w.prob u * (c*f u) = c * ∑ u, w.prob u * f u := by
    simp only [mul_sum, mul_left_comm _ c]
  rw [gap, he, negMulLog_mul, gap]
  simp only [negMulLog_mul, mul_add, mul_sub, mul_sum, sum_mul, sum_add_distrib,
    mul_left_comm _ c, mul_assoc]
  ring

private theorem logSum (b r : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, r i = 0 → b i = 0)
    (hB : 0 < ∑ i, b i) (hR : 0 < ∑ i, r i) :
    (∑ i, b i) * (log (∑ i, b i) - log (∑ i, r i)) ≤
      ∑ i, b i * (log (b i) - log (r i)) := by
  let c := (∑ i, b i) / (∑ i, r i)
  have hc : 0 < c := div_pos hB hR
  have h (i : ι) : b i * log c ≤
      b i * (log (b i) - log (r i)) + c * r i - b i := by
    rcases (hb i).eq_or_lt with hz | hi
    · simp only [← hz, zero_mul, zero_add, sub_zero]
      exact mul_nonneg hc.le (hr i)
    have hj := lt_of_le_of_ne (hr i) (fun h => hi.ne' (hs i h.symm))
    have hl := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (mul_pos hc hj) hi)) hi.le
    rw [log_div (mul_pos hc hj).ne' hi.ne', log_mul hc.ne' hj.ne',
      mul_sub, mul_sub, mul_div_cancel₀ _ hi.ne'] at hl
    linarith
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  have hs' : c * (∑ i, r i) = ∑ i, b i := div_mul_cancel₀ _ hR.ne'
  rw [← sum_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, hs', add_sub_cancel_right,
    show log c = _ from log_div hB.ne' hR.ne'] at ht
  exact ht

private theorem gap_eq (w : Law α) (f : α → ℝ) :
    gap w f = ∑ u, w.prob u * (f u * (log (f u) - log (∑ v, w.prob v * f v))) := by
  simp only [gap, negMulLog, neg_mul, mul_neg, sum_neg_distrib, mul_sub,
    ← mul_assoc, sum_sub_distrib, ← sum_mul]
  ring

private theorem gap_sum (w : Law α) (f : ι → α → ℝ)
    (hn : ∀ i u, 0 ≤ f i u) (hp : ∀ u, 0 < ∑ i, f i u) :
    gap w (fun u => ∑ i, f i u) ≤ ∑ i, gap w (f i) := by
  let r := fun i => ∑ u, w.prob u * f i u
  have hr (i : ι) : 0 ≤ r i := sum_nonneg (fun u _ => mul_nonneg (w.nonneg u) (hn i u))
  have hr' : ∑ u, w.prob u * ∑ i, f i u = ∑ i, r i := by
    simp only [mul_sum]
    rw [sum_comm]
  have hR : 0 < ∑ i, r i := by
    rw [← hr']
    have hw : ∃ u, 0 < w.prob u := by
      by_contra! h
      have hh := sum_nonpos (s := univ) (fun u _ => h u)
      rw [w.total] at hh
      norm_num at hh
    obtain ⟨u, hu⟩ := hw
    exact sum_pos' (fun v _ => mul_nonneg (w.nonneg v) (hp v).le)
      ⟨u, mem_univ _, mul_pos hu (hp u)⟩
  simp only [gap_eq, hr']
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [← mul_sum]
  rcases (w.nonneg u).eq_or_lt with hz | hu
  · simp [← hz]
  refine mul_le_mul_of_nonneg_left (logSum (fun i => f i u) r
    (fun i => hn i u) hr ?_ (hp u) hR) hu.le
  intro i hi
  have hle : w.prob u * f i u ≤ r i := single_le_sum
    (f := fun v => w.prob v * f i v) (fun v _ => mul_nonneg (w.nonneg v) (hn i v))
    (mem_univ _)
  exact le_antisymm (nonpos_of_mul_nonpos_right (hle.trans_eq hi) hu) (hn i u)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {p : Law ι}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mix_pdf (s : Split p α) (x : ι → E) (y : E) :
    ∑ u, s.weight.prob u * pdf (s.post u) x y = pdf p x y := by
  simp only [← FiniteLabels.density_eq, FiniteLabels.density, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, s.mix]

private def infoDensity (s : Split p α) (x : ι → E) (y : E) :=
  gap s.weight (fun u => pdf (s.post u) x y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem infoDensity_eq (s : Split p α) (x : ι → E) (y : E) :
    infoDensity s x y = pdf p x y * loss p x y -
      ∑ u, s.weight.prob u * (pdf (s.post u) x y * loss (s.post u) x y) := by
  simp only [infoDensity, gap, mix_pdf, negMulLog, loss, mul_neg, neg_mul]

private theorem info_integrable (s : Split p α) (x : ι → E) :
    Integrable (infoDensity s x) := by
  rw [show infoDensity s x = _ from funext (infoDensity_eq s x)]
  exact (integrable_pdf_loss p x x).sub (integrable_finsetSum _ fun u _ =>
    (integrable_pdf_loss (s.post u) x x).const_mul _)

private theorem info_eq (s : Split p α) (x : ι → E) :
    s.outputInfo x = 2 * ∫ y, infoDensity s x y := by
  simp_rw [infoDensity_eq]
  rw [integral_sub (integrable_pdf_loss p x x)
    (integrable_finsetSum _ fun u _ => (integrable_pdf_loss (s.post u) x x).const_mul _),
    integral_finsetSum _ (fun u _ => (integrable_pdf_loss (s.post u) x x).const_mul _)]
  simp only [integral_const_mul, Split.outputInfo, gaussian_eq, entropy]

theorem Split.outputInfo_nonneg (s : Split p α) (x : ι → E) :
    0 ≤ s.outputInfo x := by
  rw [info_eq]
  refine mul_nonneg zero_le_two (integral_nonneg fun y => sub_nonneg.mpr ?_)
  simpa only [smul_eq_mul] using concaveOn_negMulLog.le_map_sum
    (fun u _ => s.weight.nonneg u) s.weight.total
    (fun u _ => show pdf (s.post u) x y ∈ Set.Ici 0 from (pdf_pos _ _ _).le)

theorem Split.outputInfo_le_inputInfo (s : Split p α) (x : ι → E) :
    s.outputInfo x ≤ s.inputInfo := by
  let f := fun i : ι => pdf p (fun _ => x i)
  let d := fun i => gap s.weight (fun u => (s.post u).prob i)
  have he (u : α) (y : E) :
      pdf (s.post u) x y = ∑ i, f i y * (s.post u).prob i := by
    simp only [f, ← FiniteLabels.density_eq, FiniteLabels.density,
      ← sum_mul, p.total, one_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hi (i : ι) (_ : i ∈ univ) : Integrable (fun y => f i y * d i) :=
    (integrable_pdf p (fun _ => x i)).mul_const _
  have h (y : E) : infoDensity s x y ≤ ∑ i, f i y * d i := by
    simp only [infoDensity, he]
    refine (gap_sum s.weight (fun i u => f i y * (s.post u).prob i)
      (fun i u => mul_nonneg (pdf_pos _ _ _).le ((s.post u).nonneg i))
      (fun u => (pdf_pos (s.post u) x y).trans_eq (he u y))).trans_eq ?_
    exact sum_congr rfl fun i _ => gap_mul s.weight (f i y) _
  have hl := integral_mono (info_integrable s x) (integrable_finsetSum _ hi) h
  rw [integral_finsetSum _ hi] at hl
  simp only [integral_mul_const, f, integral_pdf, one_mul] at hl
  rw [info_eq, Split.inputInfo]
  refine mul_le_mul_of_nonneg_left (hl.trans_eq ?_) zero_le_two
  simp only [d, gap, s.mix, disc, sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_comm]

/-- Lift the label across an independent finite variable. -/
def Split.leftProd (s : Split p α) (q : Law κ) :
    Split (ShiftLaw.mix q p) α where
  weight := s.weight
  post u := ShiftLaw.mix q (s.post u)
  mix ij := by
    simp only [ShiftLaw.mix, mul_left_comm _ (q.prob _), ← mul_sum, s.mix]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pdf_plus (q : Law κ) (p : Law ι) (z : κ → E) (x : ι → E) (y : E) :
    pdf (ShiftLaw.mix q p) (fun ij => z ij.1 + x ij.2) y =
      ∑ i, q.prob i * pdf p x (y - z i) := by
  have he : (fun ij : κ × ι => z ij.1 + x ij.2) = ShiftLaw.clouds x z 1 :=
    funext fun _ => by rw [ShiftLaw.clouds, one_smul, add_comm]
  rw [he, ← ShiftLaw.avg_eq_pdf, ShiftLaw.avg]
  simp only [ShiftLaw.row, one_smul]

theorem Split.outputInfo_add_le (s : Split p α) (q : Law κ) (z : κ → E) (x : ι → E) :
    (s.leftProd q).outputInfo (fun ij => z ij.1 + x ij.2) ≤ s.outputInfo x := by
  have hi (i : κ) (_ : i ∈ univ) :
      Integrable (fun y => q.prob i * infoDensity s x (y - z i)) :=
    ((info_integrable s x).comp_sub_right _).const_mul _
  have h (y : E) :
      infoDensity (s.leftProd q) (fun ij => z ij.1 + x ij.2) y ≤
        ∑ i, q.prob i * infoDensity s x (y-z i) := by
    simp only [infoDensity, leftProd, pdf_plus]
    refine (gap_sum s.weight (fun i u => q.prob i * pdf (s.post u) x (y-z i))
      (fun i u => mul_nonneg (q.nonneg i) (pdf_pos _ _ _).le)
      (fun u => (pdf_pos _ _ _).trans_eq (pdf_plus q (s.post u) z x y))).trans_eq ?_
    exact sum_congr rfl fun i _ => gap_mul s.weight (q.prob i) _
  have hl := integral_mono (info_integrable _ _) (integrable_finsetSum _ hi) h
  rw [integral_finsetSum _ hi] at hl
  simp only [integral_const_mul, integral_sub_right_eq_self (infoDensity s x), ← sum_mul,
    q.total, one_mul] at hl
  rw [info_eq, info_eq]
  exact mul_le_mul_of_nonneg_left hl zero_le_two

end Six.Label

namespace Six.Label
open Letters Letters.Entropy MeasureTheory Finset

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {p : Law ι}

private theorem entropy_comm (q : Law κ) (p : Law ι) (z : κ → E) (x : ι → E) :
    entropy (ShiftLaw.mix q p) (fun ij => z ij.1 + x ij.2) =
      entropy (ShiftLaw.mix p q) (fun ji => x ji.1 + z ji.2) := by
  have he (y : E) :
      pdf (ShiftLaw.mix q p) (fun ij => z ij.1 + x ij.2) y =
      pdf (ShiftLaw.mix p q) (fun ji => x ji.1 + z ji.2) y := by
    simp only [← FiniteLabels.density_eq, FiniteLabels.density, ShiftLaw.mix,
      Fintype.sum_prod_type, add_comm (z _) (x _), mul_comm (q.prob _) (p.prob _)]
    rw [sum_comm]
  simp only [entropy, loss, he]

theorem Split.noisy_add (s : Split p α) (q : Law κ) (z : κ → E) (x : ι → E) :
    2 * entropy (ShiftLaw.mix q p) (fun ij => z ij.1 + x ij.2) ≤
      (∑ u, s.weight.prob u * (2 * entropy (ShiftLaw.mix q (s.post u))
        (fun ij => z ij.1 + x ij.2))) + s.outputInfo x := by
  have h := s.outputInfo_add_le q z x
  rw [outputInfo] at h
  simp only [leftProd, gaussian_eq] at h
  simp only [mul_left_comm _ (2:ℝ), ← mul_sum]
  linarith only [h]

theorem Split.noisy_add_left (s : Split p α) (q : Law κ) (x : ι → E) (z : κ → E) :
    2 * entropy (ShiftLaw.mix p q) (fun ij => x ij.1 + z ij.2) ≤
      (∑ u, s.weight.prob u * (2 * entropy (ShiftLaw.mix (s.post u) q)
        (fun ij => x ij.1 + z ij.2))) + s.inputInfo := by
  have h := s.noisy_add q z x
  simp only [entropy_comm q _ z x] at h
  exact h.trans (add_le_add le_rfl (s.outputInfo_le_inputInfo x))

end Six.Label

namespace Six.Word
open Letters Letters.Channel Six.Label Real Finset

variable {n : ℕ} (x y : Word n) {α β : Type} [Fintype α] [Fintype β] {g q a : ℝ}

private theorem H_join (a : ℝ) (hg : 0 < g) :
    (x.join y a).H g = 2 * Entropy.entropy (ShiftLaw.mix x.p y.p)
      (fun ij => (√g)⁻¹ • x.X ij.1 + ((√g)⁻¹ * a) • y.X ij.2) +
      (n * log g - n * (1 + log (2 * π))) := by
  rw [H_eq _ hg, add_sub_assoc]
  refine congrArg (fun z : ℝ => 2 * z + (n * log g - n * (1 + log (2 * π)))) ?_
  change Entropy.entropy (ShiftLaw.mix x.p y.p)
    (fun ij => (√g)⁻¹ • (x.X ij.1 + a • y.X ij.2)) = _
  simp only [smul_add, mul_smul]

/-- Disclosing the first label costs at most its information about
the first input. Subtract the corresponding class mean. -/
theorem H_disclose (s : Split x.p α) (a : ℝ) (hg : 0 < g) :
    (x.join y a).H g ≤
      (∑ u, s.weight.prob u * ((x.fiber s u).join y a).H g) + s.inputInfo := by
  let f := fun ij : x.I × y.I => (√g)⁻¹ • x.X ij.1 + ((√g)⁻¹*a) • y.X ij.2
  have he (u : α) : ((x.fiber s u).join y a).H g =
      2 * Entropy.entropy (ShiftLaw.mix (s.post u) y.p) f +
      (n * log g - n * (1 + log (2 * π))) := by
    rw [H_join _ _ _ hg]
    refine congrArg (fun z : ℝ => 2 * z + (n * log g - n * (1 + log (2 * π)))) ?_
    change Entropy.entropy (ShiftLaw.mix (s.post u) y.p)
      (fun ij => (√g)⁻¹ • (x.X ij.1 - x.μ s u) + ((√g)⁻¹*a) • y.X ij.2) = _
    rw [← entropy_sub _ f ((√g)⁻¹ • x.μ s u)]
    refine congrArg (Entropy.entropy (ShiftLaw.mix (s.post u) y.p)) ?_
    funext ij
    simp only [f, smul_sub]
    abel
  have h := s.noisy_add_left y.p (fun i => (√g)⁻¹ • x.X i)
      (fun j => ((√g)⁻¹*a) • y.X j)
  rw [H_join _ _ _ hg]
  simp only [he, mul_add, sum_add_distrib, ← sum_mul, s.weight.total, one_mul]
  conv_rhs => rw [add_right_comm]
  exact add_le_add h le_rfl

private theorem scaled_info (t : Split y.p β) (ha : a^2 = g) (hg : 0 < g) :
    t.outputInfo (fun j => ((√g)⁻¹*a) • y.X j) = t.outputInfo y.X := by
  have hc : ((√g)⁻¹*a)^2 = (1:ℝ)^2 := by
    rw [mul_pow, inv_pow, sq_sqrt hg.le, ha, inv_mul_cancel₀ hg.ne', one_pow]
  have he (p : Entropy.Law y.I) :
      Entropy.entropy p (fun j => ((√g)⁻¹*a) • y.X j) = Entropy.entropy p y.X := by
    have hs := PrivateComparison.scalar_entropy p y.X hc
    rw [one_smul] at hs
    exact hs
  simp only [Split.outputInfo, gaussian_eq, he]

/-- At the interference-to-noise scale, removing the independent first
word leaves exactly a clean observation up to sign. -/
theorem H_disclose_right (t : Split y.p β) (ha : a^2 = g) (hg : 0 < g) :
    (x.join y a).H g ≤
      (∑ v, t.weight.prob v * (x.join (y.fiber t v) a).H g) + t.outputInfo y.X := by
  let f := fun ij : x.I × y.I => (√g)⁻¹ • x.X ij.1 + ((√g)⁻¹*a) • y.X ij.2
  have he (v : β) : (x.join (y.fiber t v) a).H g =
      2 * Entropy.entropy (ShiftLaw.mix x.p (t.post v)) f +
      (n * log g - n * (1 + log (2 * π))) := by
    rw [H_join _ _ _ hg]
    refine congrArg (fun z : ℝ => 2 * z + (n * log g - n * (1 + log (2 * π)))) ?_
    change Entropy.entropy (ShiftLaw.mix x.p (t.post v))
      (fun ij => (√g)⁻¹ • x.X ij.1 + ((√g)⁻¹*a) • (y.X ij.2 - y.μ t v)) = _
    rw [← entropy_sub _ f (((√g)⁻¹*a) • y.μ t v)]
    refine congrArg (Entropy.entropy (ShiftLaw.mix x.p (t.post v))) ?_
    funext ij
    simp only [f, smul_sub, add_sub_assoc]
  have h := t.noisy_add x.p (fun i => (√g)⁻¹ • x.X i)
      (fun j => ((√g)⁻¹*a) • y.X j)
  rw [scaled_info y t ha hg] at h
  rw [H_join _ _ _ hg]
  simp only [he, mul_add, sum_add_distrib, ← sum_mul, t.weight.total, one_mul]
  conv_rhs => rw [add_right_comm]
  exact add_le_add h le_rfl

theorem H_pair_post (s : Split x.p α) (t : Split y.p β) (ha : a^2 = g)
    (hg : 0 < g) (hq : 0 ≤ q) :
    (∑ u, s.weight.prob u * ∑ v, t.weight.prob v *
      ((x.fiber s u).join (y.fiber t v) a).H g) =
      n*log (q+g*(1+q)) + (x.err s q + g*y.err t q)/(q+g*(1+q))
        - x.pairD y s t a g q := by
  let A := q+g*(1+q)
  have hc : 0 < A := by unfold A; positivity
  have he (u : α) (v : β) :
      ((x.fiber s u).join (y.fiber t v) a).H g =
      n*log A + (((x.fiber s u).energy-n*q)+g*((y.fiber t v).energy-n*q))/A -
      ((x.fiber s u).join (y.fiber t v) a).D g A := by
    rw [D, energy_join, ha]
    field_simp
    unfold A
    ring
  change _ = n*log A + (x.err s q + g*y.err t q)/A - _
  simp only [he, pairD, err, mul_add, mul_sub, sum_sub_distrib, sum_add_distrib,
    ← mul_div_assoc, ← sum_div, mul_left_comm _ g, ← mul_sum, ← sum_mul,
    t.weight.total, s.weight.total, one_mul]
  rw [← mul_add g 1 q]

theorem H_pair (s : Split x.p α) (t : Split y.p β) (ha : a^2 = g)
    (hg : 0 < g) (hq : 0 ≤ q) :
    (x.join y a).H g ≤
      n*log (q+g*(1+q)) + (x.err s q + g*y.err t q)/(q+g*(1+q))
        - x.pairD y s t a g q + s.inputInfo + t.outputInfo y.X := by
  have h := sum_le_sum (s := univ) (fun u _ =>
    mul_le_mul_of_nonneg_left ((x.fiber s u).H_disclose_right y t ha hg)
      (s.weight.nonneg u))
  simp only [mul_add, sum_add_distrib, ← sum_mul, s.weight.total, one_mul] at h
  rw [x.H_pair_post y s t ha hg hq] at h
  rw [add_right_comm _ s.inputInfo]
  exact (x.H_disclose y s a hg).trans (add_le_add h le_rfl)

end Six.Word
