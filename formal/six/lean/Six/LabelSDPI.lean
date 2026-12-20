import Six.Label

/-! A class that gains nothing from further splitting satisfies the
relative entropy contraction inequality for Gaussian observations.
Take split weights t/(1+t) and 1/(1+t). The second posterior is
p + t(p-q), whose divergence from p is bounded by a quadratic in t. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy MeasureTheory Filter Finset Real
open scoped Topology

variable {ι : Type} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Relative entropy contraction for every alternative supported by the prior. -/
def SDPI (x : ι → E) (ρ : ℝ) (p : Law ι) : Prop :=
  ∀ q : Law ι, (∀ i, p.prob i = 0 → q.prob i = 0) →
    (∫ y, pdf q x y * (log (pdf q x y) - log (pdf p x y))) ≤
      ρ * (∑ i, q.prob i * (log (q.prob i) - log (p.prob i)))

private theorem cross_integrable (p q : Law ι) (x : ι → E) :
    Integrable (fun y => pdf q x y * loss p x y) := by
  have he (y : E) : pdf q x y = ∑ i, q.prob i * pdf p (fun _ => x i) y := by
    simp only [← FiniteLabels.density_eq, FiniteLabels.density, ← sum_mul, p.total, one_mul]
  simp_rw [he, sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_pdf_loss p (fun _ => x i) x).const_mul _

theorem integrable_outputKL (p q : Law ι) (x : ι → E) :
    Integrable (fun y => pdf q x y * (log (pdf q x y) - log (pdf p x y))) := by
  have h := (cross_integrable p q x).sub (integrable_pdf_loss q x x)
  simpa only [Pi.sub_def, loss, mul_neg, neg_sub_neg, mul_sub] using h

private def Din (p q : Law ι) :=
  ∑ i, q.prob i * (log (q.prob i) - log (p.prob i))

private def Dout (p q : Law ι) (x : ι → E) :=
  ∫ y, pdf q x y * (log (pdf q x y) - log (pdf p x y))

private theorem Dout_nonneg (p q : Law ι) (x : ι → E) : 0 ≤ Dout p q x := by
  have h (y : E) : pdf q x y - pdf p x y ≤
      pdf q x y * (log (pdf q x y) - log (pdf p x y)) := by
    have hp := pdf_pos p x y
    have hq := pdf_pos q x y
    have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq)) hq.le
    rw [log_div hp.ne' hq.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hq.ne'] at hu
    linarith
  have hv := integral_mono ((integrable_pdf q x).sub (integrable_pdf p x))
    (integrable_outputKL p q x) h
  rw [Pi.sub_def, integral_sub (integrable_pdf q x) (integrable_pdf p x),
    integral_pdf, integral_pdf, sub_self] at hv
  exact hv

private theorem Dout_eq (p q : Law ι) (x : ι → E) :
    Dout p q x = (∫ y, pdf q x y * loss p x y) - gaussian x q.prob := by
  rw [gaussian_eq, Entropy.entropy, ← integral_sub (cross_integrable p q x)
    (integrable_pdf_loss q x x)]
  simp only [Dout, loss, mul_neg, neg_sub_neg, mul_sub]

private theorem Dout_mix {p q r : Law ι} {t : ℝ} (x : ι → E)
    (hm : ∀ i, (1+t)*p.prob i = t*q.prob i + r.prob i) :
    t*Dout p q x + Dout p r x =
      (1+t)*gaussian x p.prob - (t*gaussian x q.prob + gaussian x r.prob) := by
  have hpdf (y : E) : (1+t)*pdf p x y = t*pdf q x y + pdf r x y := by
    simp only [← FiniteLabels.density_eq, FiniteLabels.density, mul_sum, ← mul_assoc, hm,
      add_mul, sum_add_distrib]
  have hi : (1+t)*gaussian x p.prob =
      t*(∫ y, pdf q x y * loss p x y) + ∫ y, pdf r x y * loss p x y := by
    rw [gaussian_eq, Entropy.entropy, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((cross_integrable p q x).const_mul t) (cross_integrable p r x)]
    apply integral_congr_ae
    filter_upwards with y
    rw [← mul_assoc, hpdf, add_mul, mul_assoc]
  rw [Dout_eq, Dout_eq, hi]
  ring

private theorem Din_mix {p q r : Law ι} {t : ℝ}
    (hm : ∀ i, (1+t)*p.prob i = t*q.prob i + r.prob i) :
    t*Din p q + Din p r =
      (1+t)*disc p.prob - (t*disc q.prob + disc r.prob) := by
  simp only [Din, disc, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold negMulLog
  linear_combination log (p.prob i) * hm i

private theorem chi_point {p q t : ℝ} (hp : 0 ≤ p) (ha : p = 0 → q = 0)
    (hr : 0 ≤ p+t*(p-q)) :
    (p+t*(p-q)) * (log (p+t*(p-q)) - log p) ≤
      (p+t*(p-q)) - p + t^2 * ((p-q)^2 / p) := by
  rcases hp.eq_or_lt with he | hp
  · rw [ha he.symm, ← he]
    simp
  set r := p+t*(p-q)
  have he : r - p + t^2 * ((p-q)^2 / p) = r*(r/p-1) := by
    unfold r
    field_simp
    ring
  rw [he]
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr, zero_mul, zero_mul]
  rw [← log_div hr.ne' hp.ne']
  exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr hp)) hr.le

private def chi (p q : Law ι) := ∑ i, (p.prob i-q.prob i)^2 / p.prob i

private theorem Din_upper {p q r : Law ι} {t : ℝ} (ha : ∀ i, p.prob i = 0 → q.prob i = 0)
    (hr : ∀ i, r.prob i = p.prob i + t*(p.prob i-q.prob i)) :
    Din p r ≤ t^2 * chi p q := by
  calc
    _ ≤ ∑ i, (r.prob i - p.prob i + t^2*((p.prob i-q.prob i)^2 / p.prob i)) := by
      refine sum_le_sum fun i _ => ?_
      rw [hr i]
      exact chi_point (p.nonneg i) (ha i) (hr i ▸ r.nonneg i)
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, r.total, p.total, sub_self, zero_add, ← mul_sum]
      rfl

private theorem complement {p q : Law ι} (ha : ∀ i, p.prob i = 0 → q.prob i = 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r : Law ι, ∀ i, r.prob i = p.prob i + t*(p.prob i-q.prob i) := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 ≤ p.prob i + t*(p.prob i-q.prob i) := by
    refine eventually_all.mpr fun i => ?_
    rcases (p.nonneg i).eq_or_lt with he | hp
    · simp [ha i he.symm, ← he]
    have hc : ContinuousAt (fun t : ℝ => p.prob i + t*(p.prob i-q.prob i)) 0 := by fun_prop
    exact hc.eventually (le_mem_nhds (by simpa using hp))
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
  refine ⟨⟨fun i => p.prob i + t*(p.prob i-q.prob i), ht, ?_⟩, fun _ => rfl⟩
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, p.total, q.total]
  ring

private theorem binary_bound {p q r : Law ι} {t c : ℝ} {x : ι → E} (h : NoGain x c p)
    (ht : 0 < t) (hm : ∀ i, (1+t)*p.prob i = t*q.prob i + r.prob i) :
    c * (t*Dout p q x + Dout p r x) ≤ (c-1) * (t*Din p q + Din p r) := by
  have hd : 0 < 1+t := by positivity
  let w : Law Bool :=
    { prob := fun b => if b then t/(1+t) else 1/(1+t)
      nonneg := by intro b; split <;> positivity
      total := by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; field_simp; ring }
  let s : Split p Bool :=
    { weight := w
      post := fun b => if b then q else r
      mix := by
        intro i
        simp only [Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true]
        field_simp
        linarith only [hm i] }
  have hs := h s
  simp only [Split.outputInfo, Split.inputInfo, s, w, Fintype.sum_bool,
    ↓reduceIte, Bool.false_eq_true] at hs
  rw [Dout_mix x hm, Din_mix hm]
  field_simp at hs
  linarith only [hs]

/-- A refinement with a rare first class detects the divergence of any
supported alternative. Only the finite input needs a remainder estimate. -/
theorem NoGain.sdpi {x : ι → E} {c : ℝ} {p : Law ι} (h : NoGain x c p)
    (hc : 1 < c) : SDPI x ((c-1)/c) p := by
  intro q ha
  have hc' : 0 < c := zero_lt_one.trans hc
  change Dout p q x ≤ (c-1)/c * Din p q
  rw [div_mul_eq_mul_div, le_div_iff₀ hc']
  have htend : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => (c-1) * (Din p q + t*chi p q))
      (𝓝[>] (0:ℝ)) (𝓝 ((c-1)*Din p q)) := by
    simpa using ((htend.mul_const (chi p q)).const_add (Din p q)).const_mul (c-1)
  apply ge_of_tendsto hlim
  filter_upwards [complement ha, self_mem_nhdsWithin] with t hr ht
  obtain ⟨r, hr⟩ := hr
  have ht' : 0 < t := ht
  have hm : ∀ i, (1+t)*p.prob i = t*q.prob i + r.prob i := by
    intro i
    rw [hr i]
    ring
  apply le_of_mul_le_mul_left _ ht'
  linarith only [binary_bound h ht' hm,
    mul_le_mul_of_nonneg_left (Din_upper ha hr) (sub_nonneg.mpr hc.le),
    mul_nonneg hc'.le (Dout_nonneg p r x)]

end Six.Label
