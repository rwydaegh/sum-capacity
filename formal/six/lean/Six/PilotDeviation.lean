import Six.PilotCharge

/-! Conditional entropy after disclosing the pilot and a label of
the remaining coordinates. All quantities are evaluated using the
same posteriors, including in classes with duplicate letters. -/
noncomputable section
namespace Six.PilotCharge
open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Six.Label Six.Comparison
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x)
    (s : Labels x k d) (E : Finset (Fin d.dimV))

/-- Entropy given the pilot value and the label, averaged over that
label, in doubled units above standard Gaussian noise. -/
def postH (y : Space d.dimK) :=
  ∑ a, (s y).weight.prob a * (2 * entropy ((s y).post a) d.symbol -
    d.dimV * (1 + log (2 * π)))

/-- Total within-class variance in coordinates E. -/
def partEnergy (y : Space d.dimK) :=
  ∑ a, (s y).weight.prob a * ∑ l ∈ E,
    HeatBlocks.energy d.basis ((s y).post a) (center ((s y).post a) d.symbol) l

theorem integrable_postH
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    Integrable (postH x k d s) (law x k d) := by
  let f (p : Fin d.count → ℝ) :=
    2 * gaussian d.symbol p - d.dimV * (1 + log (2 * π))
  have hf : ContinuousOn f (FiniteLabels.laws (Fin d.count)) :=
    (continuousOn_const.mul (FiniteLabels.continuousOn_entropy d.symbol)).sub continuousOn_const
  unfold postH
  simpa only [f, gaussian_eq] using integrable_avg s (law x k d) hw hp hf

theorem integrable_partEnergy
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    Integrable (partEnergy x k d s E) (law x k d) := by
  let U (p : Fin d.count → ℝ) := ∑ i, p i • d.symbol i
  have hu : Continuous U := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const
  let f (p : Fin d.count → ℝ) :=
    ∑ l ∈ E, ∑ i, p i * ⟪d.basis l,d.symbol i - U p⟫^2
  have hf : Continuous f := continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul
      ((continuous_const.inner (continuous_const.sub hu)).pow 2)
  unfold partEnergy
  simpa only [f,U,HeatBlocks.energy,center] using integrable_avg s (law x k d) hw hp hf.continuousOn

theorem deviation_eq (t : ℝ) (y : Space d.dimK) :
    deviation x k d s t y =
      ∑ a, (s y).weight.prob a * classD x d t ((s y).post a).prob := by
  unfold deviation FineBlock.condD
  apply sum_congr rfl
  intro a _
  exact congrArg ((s y).weight.prob a * ·) (classD_eq x k d s t y a)

theorem integrable_deviation_of (t : ℝ)
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    Integrable (deviation x k d s t) (law x k d) := by
  rw [funext (deviation_eq x k d s t)]
  exact integrable_avg s (law x k d) hw hp (classD_cont x d t)

variable {q : ℝ}

private theorem cross_sum (z : Fin d.dimV → ℝ)
    (hq : 0 ≤ q) (hQ : ∀ l, d.Q l = if l ∈ E then q else 0) :
    (∑ l, (log (d.Q l + 1) + (z l + 1)/(d.Q l+1) - 1)) =
      E.card * log (1+q) + ((∑ l ∈ E, z l) - E.card*q)/(1+q) +
        ∑ l ∈ Eᶜ, z l := by
  rw [← sum_add_sum_compl E]
  congr 1
  · have h (l : Fin d.dimV) (hl : l ∈ E) :
        log (d.Q l+1)+(z l+1)/(d.Q l+1)-1 = log (1+q)+(z l-q)/(1+q) := by
      rw [hQ l,ite_eq_left hl,add_comm q]
      field_simp
      ring
    rw [sum_congr rfl h,sum_add_distrib,← sum_div,sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul]
  · refine sum_congr rfl fun l hl => ?_
    rw [hQ l,ite_eq_right (mem_compl.mp hl)]
    simp

theorem classD_one (p : Law (Fin d.count))
    (hq : 0 ≤ q) (hQ : ∀ l, d.Q l = if l ∈ E then q else 0) :
    classD x d 1 p.prob =
      E.card*log (1+q) +
        ((∑ l ∈ E, HeatBlocks.energy d.basis p (center p d.symbol) l) - E.card*q)/(1+q) +
        (∑ l ∈ Eᶜ, HeatBlocks.energy d.basis p (center p d.symbol) l) -
        (2 * entropy p d.symbol - d.dimV * (1+log (2*π))) := by
  have he : FineDiagonal.centers d.basis d.symbol (fun _ => 1) = d.symbol := by
    funext j
    simp only [FineDiagonal.centers,FineRotation.diag_const,sqrt_one,inv_one,one_smul]
  rw [← cross_sum x d E (HeatBlocks.energy d.basis p (center p d.symbol)) hq hQ]
  simp only [classD,he,gaussian_eq,HeatBlocks.energy,center,log_one,sum_const_zero,
    add_zero,Space,finrank_euclideanSpace_fin]

private theorem balance {α : Type} [Fintype α] (p : Law α) (m u v D : α → ℝ)
    (c a b : ℝ) (hd : ∀ i, D i = c + (u i-a)/b + v i - m i) :
    (∑ i, p.prob i * m i) =
      c + ((∑ i, p.prob i * u i)-a)/b + (∑ i, p.prob i * v i) -
      (∑ i, p.prob i * D i) := by
  simp only [hd,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← mul_div_assoc,← sum_div,← sum_mul,p.total,one_mul]
  ring

/-- At each pilot value the contribution from the zero-reference
coordinates is their whole residual energy. -/
theorem postH_eq (hq : 0 ≤ q) (hQ : ∀ l, d.Q l = if l ∈ E then q else 0)
    (y : Space d.dimK) :
    postH x k d s y = E.card*log (1+q) +
      (partEnergy x k d s E y - E.card*q)/(1+q) + partEnergy x k d s Eᶜ y -
      deviation x k d s 1 y := by
  rw [deviation_eq]
  unfold postH partEnergy
  exact balance (s y).weight _ _ _ _ _ _ _
    (fun a => classD_one x d E ((s y).post a) hq hQ)

/-- The clean residual entropy averaged over the pilot and the
conditional label. All three corrections use that same split. -/
theorem average_postH (hq : 0 ≤ q) (hQ : ∀ l, d.Q l = if l ∈ E then q else 0)
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    (∫ y, postH x k d s y ∂law x k d) = E.card*log (1+q) +
      ((∫ y, partEnergy x k d s E y ∂law x k d) - E.card*q)/(1+q) +
      (∫ y, partEnergy x k d s Eᶜ y ∂law x k d) -
      (∫ y, deviation x k d s 1 y ∂law x k d) := by
  have he := integrable_partEnergy x k d s E hw hp
  have hb := integrable_partEnergy x k d s Eᶜ hw hp
  have hd := integrable_deviation_of x k d s 1 hw hp
  have ha : Integrable (fun y => (partEnergy x k d s E y - E.card*q)/(1+q)) (law x k d) :=
    (he.sub (integrable_const (E.card*q))).div_const (1+q)
  have hc := integrable_const (μ := law x k d) (E.card*log (1+q))
  simp_rw [postH_eq x k d s E hq hQ]
  rw [integral_sub ((hc.fun_add ha).fun_add hb) hd,
    integral_add (hc.fun_add ha) hb, integral_add hc ha, integral_div,
    integral_sub he (integrable_const _)]
  simp

end Six.PilotCharge
