import Letters.Hellinger
import Letters.MixtureFisher
import Letters.ShiftCentral
import Letters.ShiftCompare
import Letters.ShiftIncrement
import Letters.ShiftTail
import Letters.WeakSignal

/-! A finite difference estimate for the information in a clipped shift.
All entropies use the canonical volume. The noise components have unit
covariance. The map L permits a change of units and a projection. -/
noncomputable section
namespace Letters.ShiftLaw
open MeasureTheory Entropy Real Finset
open scoped RealInnerProductSpace
variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F]

def liftScore (L : F →L[ℝ] E) (q : Law κ) (z : κ → E) (y : E) :=
  L.adjoint (score q z y)

theorem lift_energy (L : F →L[ℝ] E) (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E)
    (b : ℝ) :
    let H := liftScore L (mix p q) (clouds z t b)
    let r := row q z t b
    Integrable (fun y => avg p r y * ‖H y‖^2) ∧
    (∫ y, avg p r y * ‖H y‖^2) ≤ ‖L‖^2 * fisher q z := by
  dsimp only
  rw [avg_eq_pdf]
  let m := mix p q
  let c := clouds z t b
  have hh (y : E) : ‖liftScore L m c y‖ ≤ ‖L‖ * ‖score m c y‖ := by
    simpa only [liftScore, ContinuousLinearMap.adjoint.norm_map] using L.adjoint.le_opNorm (score m c y)
  have he (y : E) : ‖pdf m c y * ‖liftScore L m c y‖^2‖ ≤
      ‖L‖^2 * (pdf m c y * ‖score m c y‖^2) := by
    have hp := pdf_pos m c y
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ pdf m c y * (‖L‖ * ‖score m c y‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hh y) _) hp.le
      _ = _ := by ring
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have meas : Measurable (liftScore L m c) := by
    exact L.adjoint.continuous.measurable.comp (measurable_score m c)
  have hi := (integrable_fisher m c).const_mul (‖L‖^2)
  have ht := hi.mono' ((integrable_pdf m c).aestronglyMeasurable.mul
    (meas.norm.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall he)
  refine ⟨ht,?_⟩
  apply le_trans (integral_mono ht hi fun y => (le_norm_self _).trans (he y))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (fisher_mixture p q z t b) (sq_nonneg _)

theorem dot_integrable (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E) (b : ℝ)
    (L : F →L[ℝ] E) (x : ι → F) :
    Integrable (dot p (row q z t b) x (liftScore L (mix p q) (clouds z t b))) := by
  let H := liftScore L (mix p q) (clouds z t b)
  let r := row q z t b
  have hf := (lift_energy L p q z t b).1
  have hp : Integrable (avg p r) := by unfold r; rw [avg_eq_pdf]; exact integrable_pdf _ _
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have hm : Measurable H := L.adjoint.continuous.measurable.comp (measurable_score _ _)
  apply integrable_finsetSum
  intro i _
  have hm' : Measurable (r i) := by unfold r row Entropy.pdf Score.density Score.component; fun_prop
  have hmx : Measurable (fun y => ⟪H y,x i⟫) := by
    simp_rw [real_inner_comm (x i) _]
    exact (innerSL ℝ (x i)).continuous.measurable.comp hm
  refine ((hp.const_mul (‖x i‖^2)).add hf).mono'
    (((hm'.const_mul _).mul hmx).aestronglyMeasurable) ?_
  filter_upwards with y
  have hpos (j : ι) : 0 ≤ p.prob j * r j y := mul_nonneg (p.nonneg j) (pdf_pos _ _ _).le
  have hle : p.prob i * r i y ≤ avg p r y := single_le_sum (fun j _ => hpos j) (mem_univ i)
  change ‖p.prob i * r i y * ⟪H y,x i⟫‖ ≤ ‖x i‖^2 * avg p r y + avg p r y * ‖H y‖^2
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hpos i),Real.norm_eq_abs]
  calc
    _ ≤ avg p r y * (‖x i‖^2 + ‖H y‖^2) := by
      exact mul_le_mul hle ((abs_real_inner_le_norm (H y) (x i)).trans
        (by nlinarith [sq_nonneg (‖x i‖-‖H y‖)])) (abs_nonneg _) ((hpos i).trans hle)
    _ = _ := by ring


def image (p : Law ι) (x : ι → F) (L : F →L[ℝ] E) (i : ι) :=
  L (center p x i)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] in
theorem mean_image (p : Law ι) (x : ι → F) (L : F →L[ℝ] E) :
    ∑ i, p.prob i • image p x L i = 0 := by
  simp only [image,← map_smul,← map_sum,center,smul_sub,sum_sub_distrib,
    ← sum_smul,p.total,one_smul,sub_self,map_zero]

omit [FiniteDimensional ℝ F] in
theorem transport (p : Law ι) (x : ι → F) (L : F →L[ℝ] E) (q : Law κ)
    (z : κ → E) (b : ℝ) (i j : ι) :
    let r := row q z (image p x L) b
    let d := fun y => (√(r i y) - √(r j y))^2
    Integrable d ∧ (∫ y, d y) ≤ b^2 * ‖x i - x j‖^2 * (‖L‖^2*fisher q z) / 4 := by
  have hh := hellinger q z (b • image p x L i) (b • image p x L j) (integrable_fisher q z)
  have hn : 0 ≤ fisher q z :=
    integral_nonneg fun y => mul_nonneg (pdf_pos _ _ _).le (sq_nonneg _)
  refine ⟨hh.1, hh.2.trans ?_⟩
  have he : b • image p x L i - b • image p x L j = b • L (x i - x j) := by
    rw [← smul_sub,image,image,← map_sub,center,center,sub_sub_sub_cancel_right]
  rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ b^2 * (‖L‖*‖x i-x j‖)^2 * fisher q z / 4 := by
      gcongr
      exact L.le_opNorm _
    _ = _ := by ring

/-- The central signal uses the exponential moment. The tail uses a
translation bound for the square root of the density. -/
theorem linear_term (p : Law ι) (x : ι → F) (L : F →L[ℝ] E) (q : Law κ)
    (z : κ → E) {k : ℕ} (h : WeakSignal.Estimates k p.prob x) {b : ℝ} (hb : 0 < b) :
    let e := exp (-(k:ℝ) / 4096)
    let t := image p x L
    (∫ y, dot p (row q z t b) t (score (mix p q) (clouds z t b)) y) ≤
      info p q z t b / b + b * ((1+e+6*√e)/2 * (‖L‖^2*fisher q z)) := by
  let R := √(k:ℝ)/4
  let u := fun i => if R < ‖x i‖ then (0 : F) else x i
  let d := tailResidual R x
  let t := image p x L
  let S := score (mix p q) (clouds z t b)
  let H := liftScore L (mix p q) (clouds z t b)
  let r := row q z t b
  let e := exp (-(k:ℝ) / 4096)
  have he : 0 < e := exp_pos _
  have hr : ∀ i y, 0 < r i y := fun _ _ => pdf_pos _ _ _
  have hu := dot_integrable p q z t b L (center p u)
  have hd := dot_integrable p q z t b L (center p d)
  have hf := lift_energy L p q z t b
  have hi := kl_integral p q z t b (avg_eq_pdf p q z t b)
  have h₁ := central_bound p u r H hr hb he h.2 hf.1 hf.2 hi.1 hu
  rw [hi.2] at h₁
  have h₂ := dot_center_tail_le p x r H (R := R) hb he hr
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h.1)
    (fun i j => (transport p x L q z b i j).1) (fun i j => (transport p x L q z b i j).2)
    hf.1 hf.2
  have hx (i : ι) : x i = u i + d i := by
    unfold u d tailResidual
    split <;> simp
  have hx' (i : ι) : center p x i = center p u i + center p d i := by
    unfold center
    simp_rw [hx,smul_add,sum_add_distrib]
    abel
  have heq : dot p r t S = fun y => dot p r (center p u) H y + dot p r (center p d) H y := by
    funext y
    unfold dot
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he' : ⟪H y,center p x i⟫ = ⟪S y,t i⟫ :=
      ContinuousLinearMap.adjoint_inner_left L _ _
    rw [← he',hx',inner_add_right,mul_add]
  change (∫ y, dot p r t S y) ≤ _
  rw [heq,integral_add hu hd]
  linarith only [h₁,h₂]


theorem info_translate (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E) (v : E) :
    info p q z (fun i => t i - v) 1 = info p q z t 1 := by
  let c := clouds z t 1
  let m := mix p q
  have he (y : E) : Entropy.pdf m (clouds z (fun i => t i - v) 1) y =
      Entropy.pdf m c (y + v) := by
    unfold Entropy.pdf Score.density
    refine sum_congr rfl fun i _ => ?_
    have he' : y - clouds z (fun i => t i - v) 1 i = y + v - c i := by
      simp only [c,clouds,one_smul]
      abel
    unfold Score.component
    rw [he']
  unfold info entropy loss
  change (∫ y, Entropy.pdf m (clouds z (fun i => t i - v) 1) y * -log (Entropy.pdf m (clouds z (fun i => t i - v) 1) y)) - _ = _
  simp_rw [he]
  rw [integral_add_right_eq_self (fun y => Entropy.pdf m c y * -log (Entropy.pdf m c y)) v]

/-- The information in one clipped signal, in doubled units. -/
theorem clipped (p : Law ι) (x : ι → F) (L : F →L[ℝ] E) (q : Law κ)
    (z : κ → E) {k K : ℕ} (hK : 4194304 ≤ K) (hk : K ≤ 4*k)
    (h : WeakSignal.Estimates k p.prob x) :
    2 * info p q z (fun i => L (x i)) 1 ≤ (1+1/(K:ℝ)^3)*(‖L‖^2 * fisher q z) := by
  let t := image p x L
  let I := info p q z t
  let J := ‖L‖^2 * fisher q z
  let M := (∑ i, p.prob i * ‖t i‖ ^ 2) / 2
  let e := exp (-(k:ℝ)/4096)
  let C := (1+e+6*√e)/2 * J
  have hq : ∀ b : ℝ, 0 < b → I b ≤ M*b^2 := by
    intro b _
    refine (info_quadratic_le p q z t b (mean_image p x L)).trans ?_
    unfold M
    exact le_of_eq (by ring)
  have hc : I 1 ≤ C := by
    apply finite_comparison hq
    intro b s hb hs
    have hl : (∫ y, dot p (row q z t b) t (score (mix p q) (clouds z t b)) y) ≤
        I b / b + b * C := linear_term p x L q z h hb
    refine (info_increment_le p q z t b s).trans ?_
    unfold M I at *
    linarith only [mul_le_mul_of_nonneg_left hl hs.le]
  have hi : I 1 = info p q z (fun i => L (x i)) 1 := by
    have ht : t = fun i => L (x i) - L (∑ j, p.prob j • x j) := by
      funext i; exact map_sub L _ _
    unfold I
    rw [ht]
    exact info_translate p q z (fun i => L (x i)) (L (∑ j, p.prob j • x j))
  rw [← hi]
  have hj : 0 ≤ J := mul_nonneg (sq_nonneg _) (integral_nonneg fun y =>
    mul_nonneg (pdf_pos _ _ _).le (sq_nonneg _))
  have he : e + 6*√e ≤ 1/(K:ℝ)^3 := exponential_error hK hk
  change 2 * I 1 ≤ (1+1/(K:ℝ)^3)*J
  unfold C at hc
  linarith only [hc,mul_le_mul_of_nonneg_right he hj]

end Letters.ShiftLaw
