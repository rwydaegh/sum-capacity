import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fisher information after smoothing

The real inner product space can be the space of square integrable random
vectors, scaled by dividing each vector by the square root of the dimension.

An alternative to the Hermite argument in the pairing estimate uses copies.
Split the final noise into `⌊a⌋₊` iid copies of the original noise and a
remainder. The variance of the remainder is nonnegative since each original
variance is at most one. For each copy use a separate opposite noise and
opposite input, retaining the prescribed correlation inside each pair.
The projected estimation errors are centered and independent across copies.
The heated score is symmetric in the copies, so its pairing with every
error is identical. This gives the needed rate without a spectral theorem.
-/

noncomputable section
namespace Letters.Heated

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A coupling of a score with orthogonal copies of an error. Only its
pairing with the error has to agree with the original experiment. -/
def Copies (s : H) (p B : ℝ) (m : ℕ) : Prop :=
  ∃ d : Fin m → H, (∀ i, ⟪s, d i⟫ = p) ∧
    (∀ i j, i ≠ j → ⟪d i, d j⟫ = 0) ∧ (∀ i, ‖d i‖ ^ 2 ≤ B)

/-- Bessel's estimate for copies of a possibly degenerate error. -/
theorem Copies.bound {s : H} {p B : ℝ} {m : ℕ} (hm : 0 < m)
    (h : Copies s p B m) : (m : ℝ) * p ^ 2 ≤ ‖s‖ ^ 2 * B := by
  obtain ⟨d, hp, ho, hd⟩ := h
  have hdiag : ‖∑ i, d i‖ ^ 2 ≤ (m : ℝ) * B := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    calc
      _ = ∑ i, ‖d i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
        · exact fun j _ hji => ho i j hji.symm
        · simp
      _ ≤ ∑ _ : Fin m, B := Finset.sum_le_sum fun i _ => hd i
      _ = _ := by simp
  have hpair : ⟪s, ∑ i, d i⟫ = (m : ℝ) * p := by simp [inner_sum, hp]
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm s (∑ i, d i)) 2
  rw [sq_abs, hpair, mul_pow, mul_pow] at hcs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
  calc
    _ = (m : ℝ) ^ 2 * p ^ 2 := by ring
    _ ≤ ‖s‖ ^ 2 * ((m : ℝ) * B) := hcs.trans (mul_le_mul_of_nonneg_left hdiag (sq_nonneg _))
    _ = _ := by ring

/-- Uniform error for the two original variances `v` and `1`. -/
def error (v a R : ℝ) : ℝ := Real.sqrt (2 / v) * R / Real.sqrt a

theorem Copies.error_le {s : H} {p a R v : ℝ} (ha : 2 ≤ a) (hv : 0 < v)
    (hs : ‖s‖ ^ 2 ≤ R) (h : Copies s p (R / v) ⌊a⌋₊) :
    |p| ≤ error v a R := by
  have hR := (sq_nonneg _).trans hs
  have ha' : 0 < a := by linarith
  have hm : a ≤ 2 * (⌊a⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one a]
  have hm' : 0 < (⌊a⌋₊ : ℝ) := by linarith
  have h₁ := h.bound (Nat.cast_pos.mp hm')
  have h₂ : a * p ^ 2 ≤ (2 / v) * R ^ 2 := by
    calc
      _ ≤ 2 * (⌊a⌋₊ : ℝ) * p ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ ≤ 2 * (R * (R / v)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (h₁.trans (mul_le_mul_of_nonneg_right hs (by positivity))) (by norm_num)
      _ = _ := by ring
  unfold error
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt ha'.le, Real.sq_sqrt (by positivity)]
  exact (le_div_iff₀ ha').mpr (by rwa [mul_comm])

/-- Orthogonality identities for the original noise `G`, the opposite
noise `G'` and the unstandardized final noise `Z`. The two regression
residuals are orthogonal to the score. The last field concerns the error
of the opposite noise predictor `b`, projected onto the range of `s`. -/
structure Coupling (s b : H) (ρ σ v a R : ℝ) where
  G : H
  G' : H
  Z : H
  score : ⟪s, Z - a • s⟫ = 0
  regress : ⟪s, a • G - σ • Z⟫ = 0
  cross : ⟪s, G' - ρ • G⟫ = 0
  copies : Copies s ⟪s, b - G'⟫ (R / v) ⌊a⌋₊

/-- The pairing estimate, for either side of one ordered experiment. -/
theorem pairing {s b : H} {ρ σ v a R : ℝ} (ha : 2 ≤ a) (hv : 0 < v)
    (hs : ‖s‖ ^ 2 ≤ R) (c : Coupling s b ρ σ v a R) :
    |⟪s, b⟫ - ρ * σ * ‖s‖ ^ 2| ≤ error v a R := by
  have h₁ := c.score
  have h₂ := c.regress
  have h₃ := c.cross
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h₁ h₂ h₃
  have hG : ⟪s, c.G⟫ = σ * ‖s‖ ^ 2 := by
    apply mul_left_cancel₀ (show a ≠ 0 by linarith)
    linarith only [h₂, congrArg (σ * ·) h₁]
  have hG' : ⟪s, c.G'⟫ = ρ * σ * ‖s‖ ^ 2 := by
    rw [sub_eq_zero.mp h₃, hG, mul_assoc]
  have h := c.copies.error_le ha hv hs
  rwa [inner_sub_right, hG'] at h

/-- A score test restricted to scalar multiples of one observable vector.
Information is measured in twice the nats per coordinate throughout. -/
def ScoreTest (s f : H) (I : ℝ) : Prop :=
  ∀ c : ℝ, 2 * ⟪c • s, f⟫ - ‖c • s‖ ^ 2 ≤ I

/-- Use the regression coefficient as the test multiplier, with attenuation
`l` for the conditional test and `l = 1` for the ordinary test. -/
theorem ScoreTest.lower {s f b : H} {I w l e : ℝ} (test : ScoreTest s f I)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hl : l ^ 2 ≤ 1)
    (hp : |⟪s, b⟫ - w * ‖s‖ ^ 2| ≤ e) (hf : ⟪s, f⟫ = l * ⟪s, b⟫) :
    w ^ 2 * l ^ 2 * ‖s‖ ^ 2 ≤ I + 2 * e := by
  have he := (abs_nonneg _).trans hp
  have hwl : w * l ^ 2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) hw').trans hl
  have h := test (w * l)
  rw [real_inner_smul_left, hf, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith only [h, mul_le_mul_of_nonneg_right hwl he,
    mul_le_mul_of_nonneg_left (abs_le.mp hp).1 (mul_nonneg hw (sq_nonneg l))]

/-- The two regressions and two tests in one order of the chain rule.
`x` is the projected heated Fisher trace on the side starting at variance
`v`, and `y` is the trace on the side starting at variance one.
The chain inequality includes conditional data processing. -/
structure Experiment (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v a R x y I : ℝ) where
  s : H
  t : H
  b : H
  d : H
  N : H
  first : ℝ
  second : ℝ
  sx : ‖s‖ ^ 2 = x
  ty : ‖t‖ ^ 2 = y
  left : Coupling s d (Real.sqrt (1 - v)) (Real.sqrt v) v a R
  right : Coupling t b (Real.sqrt (1 - v)) 1 v a R
  independent : ⟪s, N⟫ = 0
  ordinary : ScoreTest t b first
  conditional : ScoreTest s (Real.sqrt (1 - 1 / a) • d - (Real.sqrt a)⁻¹ • N) second
  chain : first + second ≤ I

variable {v a R x y I : ℝ}

/-- The exact attenuation is retained in the first trace. -/
theorem Experiment.lower (z : Experiment H v a R x y I)
    (ha : 2 ≤ a) (hv : 0 < v) (hv' : v ≤ 1) (hR : x + y ≤ R) :
    (1 - v) * (y + v * (1 - 1 / a) * x) ≤ I + 4 * error v a R := by
  have ha' : 0 < a := by linarith
  have hv₀ : 0 ≤ 1 - v := by linarith
  have hl : 0 ≤ 1 - 1 / a := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 1) (show 1 ≤ a by linarith) |>.trans (by norm_num))
  have hl' : Real.sqrt (1 - 1 / a) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt hl]
    exact sub_le_self _ (by positivity)
  have hc : Real.sqrt (1 - v) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hw : Real.sqrt (1 - v) * Real.sqrt v ≤ 1 :=
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc).trans (Real.sqrt_le_one.mpr hv')
  have hs : ‖z.s‖ ^ 2 ≤ R := by linarith [z.sx, z.ty, sq_nonneg ‖z.t‖]
  have ht : ‖z.t‖ ^ 2 ≤ R := by linarith [z.sx, z.ty, sq_nonneg ‖z.s‖]
  have hp := pairing ha hv ht z.right
  rw [mul_one] at hp
  have h₁ := z.ordinary.lower (Real.sqrt_nonneg _) hc (l := 1) (by norm_num) hp (by simp)
  have h₂ := z.conditional.lower (by positivity) hw hl' (pairing ha hv hs z.left)
    (by rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, z.independent,
      mul_zero, sub_zero])
  rw [Real.sq_sqrt hv₀, z.ty] at h₁
  rw [mul_pow, Real.sq_sqrt hv₀, Real.sq_sqrt hv.le, Real.sq_sqrt hl, z.sx] at h₂
  linarith only [z.chain, h₁, h₂]

/-- The two orders can be realized on different probability spaces.
The final traces must match after exchanging the two sides. -/
theorem heated_explicit {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {J Δ : ℝ} (ha : 2 ≤ a) (hv : 0 < v) (hv' : v ≤ 1)
    (z : Experiment H v a R x y I) (z' : Experiment H' v a R y x J)
    (hR : x + y ≤ R) (comparison : I + J ≤ Δ) :
    (1 - v ^ 2) * (x + y) ≤ Δ + 8 * error v a R + (1 - v) * v * (x + y) / a := by
  have h₁ := z.lower ha hv hv' hR
  have h₂ := z'.lower ha hv hv' (by rwa [add_comm])
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁, h₂, comparison]

/-- The heated estimate with a constant depending only on the gain and
the constant in the unit-variance bound for `R`. -/
theorem heated {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {g J Δ C : ℝ} (ha : 2 ≤ a) (hv : 0 < v) (hv' : v ≤ 1) (hg : v ^ 2 = g)
    (z : Experiment H v a R x y I) (z' : Experiment H' v a R y x J)
    (hR : x + y ≤ R) (comparison : I + J ≤ Δ) (unit : R ≤ C * Δ) :
    (1 - g) * (x + y) ≤ (1 + ((1 + 8 * Real.sqrt (2 / v)) * C) / Real.sqrt a) * Δ := by
  have ha' : 0 < a := by linarith
  have hxy : 0 ≤ x + y := add_nonneg ((sq_nonneg _).trans_eq z.sx) ((sq_nonneg _).trans_eq z.ty)
  have hR' := hxy.trans hR
  have h₁ : (1 - v) * v * (x + y) / a ≤ R / Real.sqrt a := by
    have hc : (1 - v) * v ≤ 1 := (mul_le_of_le_one_left hv.le (by linarith)).trans hv'
    apply le_trans (b := R / a)
    · exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left hxy hc).trans hR) ha'.le
    · exact div_le_div_of_nonneg_left hR' (by positivity)
        (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
  rw [← hg]
  calc
    _ ≤ _ := heated_explicit ha hv hv' z z' hR comparison
    _ ≤ Δ + 8 * error v a R + R / Real.sqrt a := by gcongr
    _ = Δ + ((1 + 8 * Real.sqrt (2 / v)) / Real.sqrt a) * R := by unfold error; ring
    _ ≤ Δ + ((1 + 8 * Real.sqrt (2 / v)) / Real.sqrt a) * (C * Δ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left unit (by positivity)) _
    _ = _ := by ring

section Probability
variable {Ω Γ A E : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ} {κ : Measure A}
    {m : ℕ} {X : Fin m → Ω → Γ} {Y : Ω → A}

/-- Reindexing independent copies, with an independent parameter `Y`
that can carry a word, a label and the remaining additive noise. -/
private theorem reindex (hX : ∀ i, HasLaw (X i) ν μ) (hi : iIndepFun X μ)
    (hY : HasLaw Y κ μ) (hYX : IndepFun Y (fun ω i => X i ω) μ)
    (e : Equiv.Perm (Fin m)) :
    HasLaw (fun ω => (Y ω, fun i => X (e i) ω))
      (κ.prod (Measure.pi fun _ : Fin m => ν)) μ := by
  have he : Measurable (fun z : Fin m → Γ => fun i => z (e i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have he' : iIndepFun (fun i => X (e i)) μ := hi.precomp e.injective
  exact (hYX.comp measurable_id he).hasLaw_prod hY
    (he'.hasLaw_pi (μ := fun _ => ν) (fun i => hX (e i)))

/-- The expected pairing of a function of the sum with a single error
does not depend on which summand produced that error. -/
theorem symmetric_pairing (hX : ∀ i, HasLaw (X i) ν μ) (hi : iIndepFun X μ)
    (hY : HasLaw Y κ μ) (hYX : IndepFun Y (fun ω i => X i ω) μ)
    {G d : Γ → E} {F : A × E → E} (hG : Measurable G) (hd : Measurable d)
    (hF : Measurable F) (i j : Fin m) :
    (∫ ω, ⟪F (Y ω, ∑ k, G (X k ω)), d (X i ω)⟫ ∂μ) =
       ∫ ω, ⟪F (Y ω, ∑ k, G (X k ω)), d (X j ω)⟫ ∂μ := by
  let f (z : A × (Fin m → Γ)) := ⟪F (z.1, ∑ k, G (z.2 k)), d (z.2 j)⟫
  have hf : Measurable f := by unfold f; fun_prop
  have h (e : Equiv.Perm (Fin m)) := (reindex hX hi hY hYX e).integral_comp hf.aestronglyMeasurable
  have he := (h (Equiv.swap j i)).trans (h (Equiv.refl _)).symm
  have hsum (ω : Ω) : (∑ k, G (X (Equiv.swap j i k) ω)) = ∑ k, G (X k ω) :=
    Equiv.sum_comp (Equiv.swap j i) (fun k => G (X k ω))
  simpa only [Function.comp_def, f, hsum, Equiv.swap_apply_left, Equiv.refl_apply] using he

/-- Construct the orthogonal copies in the actual `L²` space.
The argument uses no Gaussian assumption. The score need only be a
measurable function of the independent parameter and the summed noise. -/
theorem Copies.of_iid (hX : ∀ i, HasLaw (X i) ν μ) (hi : iIndepFun X μ)
    (hY : HasLaw Y κ μ) (hYX : IndepFun Y (fun ω i => X i ω) μ)
    {G d : Γ → E} {F : A × E → E} (hG : Measurable G) (hd : Measurable d)
    (hF : Measurable F) {s : Lp E 2 μ}
    (hs : s =ᵐ[μ] fun ω => F (Y ω, ∑ k, G (X k ω)))
    (hd₂ : MemLp d 2 ν) (hzero : ∫ z, d z ∂ν = 0)
    {B : ℝ} (hB : (∫ z, ‖d z‖ ^ 2 ∂ν) ≤ B) (j : Fin m) :
    Copies s (∫ ω, ⟪s ω, d (X j ω)⟫ ∂μ) B m := by
  have hmem (i : Fin m) := (hX i).memLp_comp hd₂
  let D (i : Fin m) := (hmem i).toLp (d ∘ X i)
  have hD (i : Fin m) : D i =ᵐ[μ] d ∘ X i := (hmem i).coeFn_toLp
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i
    rw [L2.inner_def]
    refine Eq.trans ?_ ((symmetric_pairing hX hi hY hYX hG hd hF i j).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hD i, hs] with ω hi' hs'
      rw [hi', hs', Function.comp_apply]
    · apply integral_congr_ae
      filter_upwards [hs] with ω hs'
      rw [hs']
  · intro i k hik
    rw [L2.inner_def]
    have h₀ : (∫ ω, (d ∘ X i) ω ∂μ) = 0 := ((hX i).integral_comp hd₂.aestronglyMeasurable).trans hzero
    have hind := (hi.indepFun hik).comp hd hd
    have h := hind.integral_bilin ((hmem i).integrable (by norm_num))
      ((hmem k).integrable (by norm_num)) (innerSL ℝ)
    rw [h₀, map_zero, zero_apply] at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards [hD i, hD k] with ω hi' hk'
    rw [hi', hk', innerSL_apply_apply]
  · intro i
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq ?_) hB
    refine Eq.trans ?_ ((hX i).integral_comp (f := fun z => ‖d z‖ ^ 2)
      (by fun_prop))
    apply integral_congr_ae
    filter_upwards [hD i] with ω hi'
    rw [hi', real_inner_self_eq_norm_sq]
    rfl

end Probability
section Gaussian
open WithLp
variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Measure A}
    {X N : Ω → E} {Y : Ω → A} {r l : ℝ}

/-- The two rows form an orthogonal matrix. -/
private def rotate (r l : ℝ) (z : E × E) : E × E :=
  (r • z.1 + l • z.2, l • z.1 - r • z.2)

private theorem measurable_rotate (r l : ℝ) : Measurable (rotate (E := E) r l) := by
  unfold rotate
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem rotate_energy (h : r ^ 2 + l ^ 2 = 1) (u w : E) :
    ‖r • u + l • w‖ ^ 2 + ‖l • u - r • w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  linarith only [congrArg (· * (‖u‖ ^ 2 + ‖w‖ ^ 2)) h]

/-- Rotate two independent standard Gaussian vectors. The joint law, including
independence, follows directly from the characteristic function. -/
theorem rotation (hX : HasLaw X (stdGaussian E) μ) (hN : HasLaw N (stdGaussian E) μ)
    (hi : IndepFun X N μ) (h : r ^ 2 + l ^ 2 = 1) :
    HasLaw (fun ω => (r • X ω + l • N ω, l • X ω - r • N ω))
      ((stdGaussian E).prod (stdGaussian E)) μ := by
  let P := (stdGaussian E).prod (stdGaussian E)
  have hrot : HasLaw (rotate r l) P P := by
    refine ⟨(measurable_rotate _ _).aemeasurable, ?_⟩
    apply charFun_eq_prod_iff.mp
    intro t
    let u := toLp 2 (rotate r l t.ofLp)
    calc
      _ = charFun (P.map (toLp 2)) u := by
        have hto : Measurable (toLp 2 : E × E → WithLp 2 (E × E)) :=
          (MeasurableEquiv.toLp 2 _).measurable
        rw [charFun_apply, charFun_apply, Measure.map_map hto (measurable_rotate _ _),
          integral_map (hto.comp (measurable_rotate _ _)).aemeasurable (by fun_prop),
          integral_map hto.aemeasurable (by fun_prop)]
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          simp only [Function.comp_apply, prod_inner_apply, u, rotate, inner_add_left,
            inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right]
          congr 3
          ring
      _ = _ := by
        simp only [P, charFun_prod, charFun_stdGaussian, u, rotate, ← Complex.exp_add]
        have he := congrArg (fun z : ℝ => (z : ℂ)) (rotate_energy h t.ofLp.1 t.ofLp.2)
        push_cast at he
        congr 1
        linear_combination -he / 2
  exact hrot.fun_comp (hi.hasLaw_prod hX hN)

/-- The orthogonal innovation is independent even after adjoining a word
and its label to the retained noise. -/
theorem innovation (hX : HasLaw X (stdGaussian E) μ) (hN : HasLaw N (stdGaussian E) μ)
    (hi : IndepFun X N μ) (h : r ^ 2 + l ^ 2 = 1)
    (hY : HasLaw Y κ μ) (hYX : IndepFun Y (fun ω => (X ω, N ω)) μ) :
    HasLaw (fun ω => l • X ω - r • N ω) (stdGaussian E) μ ∧
    IndepFun (fun ω => (Y ω, r • X ω + l • N ω)) (fun ω => l • X ω - r • N ω) μ := by
  have hrot := rotation hX hN hi h
  have ht := measurePreserving_fst.hasLaw.fun_comp hrot
  have hu := measurePreserving_snd.hasLaw.fun_comp hrot
  have hj : HasLaw (fun ω => (Y ω, r • X ω + l • N ω, l • X ω - r • N ω))
      (κ.prod ((stdGaussian E).prod (stdGaussian E))) μ :=
    (hYX.comp measurable_id (measurable_rotate r l)).hasLaw_prod hY hrot
  have hv : HasLaw (fun ω => (Y ω, r • X ω + l • N ω)) (κ.prod (stdGaussian E)) μ :=
    (hYX.comp measurable_id (measurable_fst.comp (measurable_rotate r l))).hasLaw_prod hY ht
  refine ⟨hu, (indepFun_iff_hasLaw_prodMk_prod hv hu).mpr ?_⟩
  exact ((measurePreserving_prodAssoc κ (stdGaussian E) (stdGaussian E)).symm
    MeasurableEquiv.prodAssoc).hasLaw.fun_comp hj

/-- The noise used by the conditional score test, with the exact
coefficients of the smoothing from variance one to variance `a`. -/
theorem conditional_noise (ha : 2 ≤ a)
    (hX : HasLaw X (stdGaussian E) μ) (hN : HasLaw N (stdGaussian E) μ)
    (hi : IndepFun X N μ) (hY : HasLaw Y κ μ)
    (hYX : IndepFun Y (fun ω => (X ω, N ω)) μ) :
    HasLaw (fun ω => Real.sqrt (1 - 1 / a) • X ω - (Real.sqrt a)⁻¹ • N ω) (stdGaussian E) μ ∧
    IndepFun (fun ω => (Y ω, (Real.sqrt a)⁻¹ • X ω + Real.sqrt (1 - 1 / a) • N ω))
      (fun ω => Real.sqrt (1 - 1 / a) • X ω - (Real.sqrt a)⁻¹ • N ω) μ := by
  apply innovation hX hN hi _ hY hYX
  have ha' : 0 < a := by linarith
  have hl : 0 ≤ 1 - 1 / a := sub_nonneg.mpr ((div_le_iff₀ ha').mpr (by linarith))
  rw [inv_pow, Real.sq_sqrt ha'.le, Real.sq_sqrt hl, one_div]
  ring

/-- A centered independent Gaussian is orthogonal to the observable.
The scaling `c` allows per-coordinate normalization. -/
theorem noise_orthogonal {s U : Lp E 2 μ} {c : ℝ} {f : A → E}
    (hX : HasLaw X (stdGaussian E) μ) (hi : IndepFun Y X μ)
    (hf : Measurable f) (hs : s =ᵐ[μ] f ∘ Y)
    (hU : U =ᵐ[μ] fun ω => c • X ω) :
    ⟪s, U⟫ = 0 := by
  have hint : Integrable (f ∘ Y) μ :=
    ((Lp.memLp s).integrable (by norm_num)).congr hs
  have h := (hi.comp hf measurable_id).integral_bilin hint
    (hX.integrable IsGaussian.integrable_id) (innerSL ℝ)
  have he : (∫ ω, ⟪f (Y ω), X ω⟫ ∂μ) = 0 := by
    change (∫ ω, ⟪f (Y ω), X ω⟫ ∂μ) =
      ⟪∫ ω, f (Y ω) ∂μ, ∫ ω, X ω ∂μ⟫ at h
    rwa [hX.integral_eq, integral_id_stdGaussian, inner_zero_right] at h
  rw [L2.inner_def]
  calc
    _ = ∫ ω, c * ⟪f (Y ω), X ω⟫ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs, hU] with ω hs' hU'
      rw [hs', hU', real_inner_smul_right, Function.comp_apply]
    _ = 0 := by rw [integral_const_mul, he, mul_zero]

/-- Regression of the original noise onto the final noise. Here `r` is
`σ / √a`, and the final noise `Z` has the same coordinate normalization
`c` as the original standard noise `G`. -/
theorem regression {s G Z : Lp E 2 μ} {σ c : ℝ} {F : A × E → E}
    (hX : HasLaw X (stdGaussian E) μ) (hN : HasLaw N (stdGaussian E) μ)
    (hi : IndepFun X N μ) (hY : HasLaw Y κ μ)
    (hYX : IndepFun Y (fun ω => (X ω, N ω)) μ)
    (h : r ^ 2 + l ^ 2 = 1) (hr : a * r = σ * Real.sqrt a)
    (hF : Measurable F) (hs : s =ᵐ[μ] fun ω => F (Y ω, r • X ω + l • N ω))
    (hG : G =ᵐ[μ] fun ω => c • X ω)
    (hZ : Z =ᵐ[μ] fun ω => (c * Real.sqrt a) • (r • X ω + l • N ω)) :
    ⟪s, a • G - σ • Z⟫ = 0 := by
  obtain ⟨hu, hind⟩ := innovation hX hN hi h hY hYX
  apply noise_orthogonal (c := a * c * l) hu hind hF hs
  filter_upwards [Lp.coeFn_sub (a • G) (σ • Z), Lp.coeFn_smul a G, Lp.coeFn_smul σ Z,
    hG, hZ] with ω hsub h₁ h₂ hg hz
  simp only [hsub, Pi.sub_apply, h₁, h₂, Pi.smul_apply, hg, hz, smul_add, smul_sub, smul_smul]
  rw [show σ * (c * Real.sqrt a * r) = a * c * (r ^ 2) by
        linarith only [congrArg (· * (c * r)) hr],
      show σ * (c * Real.sqrt a * l) = a * c * l * r by
        linarith only [congrArg (· * (c * l)) hr],
      ← sub_sub, ← sub_smul,
      show a * c - a * c * (r ^ 2) = a * c * l * l by
        linarith only [congrArg (a * c * ·) h]]

end Gaussian
section Conditional
open MeasurableSpace
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n p m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem rectangle {f : Ω → E} (hp : p ≤ m₀) (hn : n ≤ m₀)
    (hi : Indep p n μ) (hf : StronglyMeasurable[p] f) (hint : Integrable f μ)
    {s t : Set Ω} (hs : MeasurableSet[p] s) (ht : MeasurableSet[n] t) :
    (∫ ω in t ∩ s, f ω ∂μ) = μ.real t • ∫ ω in s, f ω ∂μ := by
  have h := condExp_indep_eq hp hn (hf.indicator hs) hi
  rw [← setIntegral_indicator (hp _ hs),
    ← setIntegral_condExp hn (hint.indicator (hp _ hs)) ht,
    integral_congr_ae (ae_restrict_of_ae h), setIntegral_const, integral_indicator (hp _ hs)]

/-- Adjoining fresh independent randomness to the observations does not
change the estimate of any integrable random vector on the original space.
Here `p` contains both the quantity being predicted and the observations
`m`, while `n` is the sigma-algebra generated by the fresh noise. -/
theorem condExp_fresh {f : Ω → E} (hp : p ≤ m₀) (hn : n ≤ m₀) (hm : m ≤ p)
    (hi : Indep p n μ) (hf : StronglyMeasurable[p] f) (hint : Integrable f μ) :
    μ[f | m ⊔ n] =ᵐ[μ] μ[f | m] := by
  have hle : m ⊔ n ≤ m₀ := sup_le (hm.trans hp) hn
  let C := {u : Set Ω | ∃ t s, MeasurableSet[n] t ∧ MeasurableSet[m] s ∧ u = t ∩ s}
  have hC : IsPiSystem C := by
    rintro _ ⟨t, s, ht, hs, rfl⟩ _ ⟨t', s', ht', hs', rfl⟩ _
    exact ⟨t ∩ t', s ∩ s', ht.inter ht', hs.inter hs', Set.inter_inter_inter_comm _ _ _ _⟩
  have hgen : m ⊔ n = generateFrom C := by
    apply le_antisymm
    · refine sup_le (fun s hs => measurableSet_generateFrom ?_)
        (fun t ht => measurableSet_generateFrom ?_)
      · exact ⟨Set.univ, s, .univ, hs, (Set.univ_inter s).symm⟩
      · exact ⟨t, Set.univ, ht, .univ, (Set.inter_univ t).symm⟩
    · apply generateFrom_le
      rintro _ ⟨t, s, ht, hs, rfl⟩
      exact ((le_sup_right : n ≤ m ⊔ n) _ ht).inter ((le_sup_left : m ≤ m ⊔ n) _ hs)
  have hsm : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hint
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    ⟨_, hsm.mono le_sup_left, Filter.EventuallyEq.rfl⟩
  intro u hu hfin
  clear hfin
  induction u, hu using MeasurableSpace.induction_on_inter hgen hC with
  | empty => rw [setIntegral_empty, setIntegral_empty]
  | basic u hu =>
    obtain ⟨t, s, ht, hs, rfl⟩ := hu
    rw [rectangle hp hn hi (hsm.mono hm) integrable_condExp
        (hm _ hs) ht, rectangle hp hn hi hf hint (hm _ hs) ht,
        setIntegral_condExp (hm.trans hp) hint hs]
  | compl u hu ih =>
    rw [setIntegral_compl (hle _ hu) integrable_condExp, setIntegral_compl (hle _ hu) hint,
      integral_condExp (hm.trans hp), ih]
  | iUnion f hd hf ih =>
    rw [integral_iUnion (fun i => hle _ (hf i)) hd integrable_condExp.integrableOn,
      integral_iUnion (fun i => hle _ (hf i)) hd hint.integrableOn]
    exact tsum_congr ih

/-- Given the original and smoothed observations, the added noise is
known. The Gaussian innovation therefore has the stated conditional mean. -/
theorem innovation_mean {X N : Ω → E} (hp : p ≤ m₀) (hn : n ≤ m₀) (hm : m ≤ p)
    (hi : Indep p n μ) (hX : StronglyMeasurable[p] X) (hN : StronglyMeasurable[n] N)
    (hint : Integrable X μ) (hint' : Integrable N μ) (l r : ℝ) :
    μ[l • X - r • N | m ⊔ n] =ᵐ[μ] l • μ[X | m] - r • N := by
  have h := condExp_fresh hp hn hm hi hX hint
  have hle : m ⊔ n ≤ m₀ := sup_le (hm.trans hp) hn
  have he := condExp_of_stronglyMeasurable hle (hN.mono le_sup_right) hint'
  refine (condExp_sub (hint.smul l) (hint'.smul r) _).trans ?_
  refine ((condExp_smul l X _).sub (condExp_smul r N _)).trans ?_
  rw [he]
  filter_upwards [h] with ω hω
  simp only [Pi.sub_apply, Pi.smul_apply, hω]

end Conditional
section Projection
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Project the conditional mean of the unstandardized final noise onto
the active coordinates. This proves the score identity used in the coupling. -/
theorem projected_score (hm : m ≤ m₀) (ha : 0 < a) {s Z : Lp E 2 μ}
    (P : Submodule ℝ (Lp E 2 μ)) [P.HasOrthogonalProjection]
    (hs : AEStronglyMeasurable[m] s μ)
    (hmean : P.starProjection (condExpL2 E ℝ hm Z) = a • s) :
    ⟪s, Z - a • s⟫ = 0 := by
  have hmem : s ∈ P := (P.smul_mem_iff ha.ne').mp
    (hmean ▸ P.starProjection_apply_mem _)
  have he := Submodule.starProjection_inner_eq_zero
    (condExpL2 E ℝ hm Z : Lp E 2 μ) s hmem
  rw [inner_sub_left, inner_condExpL2_eq_inner_fun hm Z s hs, hmean] at he
  rwa [real_inner_comm, inner_sub_left]

/-- Only the active projection of the opposite estimation error matters. -/
theorem projected_error {s b G : H} (P : Submodule ℝ H) [P.HasOrthogonalProjection]
    (hs : s ∈ P) : ⟪s, b - G⟫ = ⟪s, P.starProjection (b - G)⟫ := by
  rw [← sub_eq_zero, ← inner_sub_right, real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero _ _ hs

/-- Degradation of both projected unit scores implies the common trace budget. -/
theorem trace_budget {n : MeasurableSpace Ω} (hm : m ≤ m₀) (hn : n ≤ m₀) {s t u w : Lp E 2 μ}
    (hs : (condExpL2 E ℝ hm u : Lp E 2 μ) = s)
    (ht : (condExpL2 E ℝ hn w : Lp E 2 μ) = t)
    (hR : ‖u‖ ^ 2 + ‖w‖ ^ 2 ≤ R) : ‖s‖ ^ 2 + ‖t‖ ^ 2 ≤ R := by
  rw [← hs, ← ht]
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_condExpL2_coe_le hm u) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_condExpL2_coe_le hn w) 2)).trans hR

end Projection
section Construction
variable {Ω Γ A B E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace A] [MeasurableSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Measure A} {η : Measure B} {ν : Measure Γ}

/-- Build the coupling used by `pairing` on a probability space.

* `Y` is the input and label, `X` the original standard noise and `N` the
  standardized increment. The final standardized noise is `r X + l N`.
* `W` is the independent part of the opposite standard noise. The coefficient
  `c'` includes both its standard deviation and the coordinate normalization.
* `D` lists the iid blocks, each containing a noise pair and the opposite
  input and label. The score also has a representation as a function of
  their summed contributions and an independent parameter `U`. The latter
  contains `Y` and the remainder of the noise.
* The given projected error of the distinguished block is a centered
  function `d` of that block. Its second moment is the MMSE input.

No regression or pairing inequality is assumed. The user of the lemma
supplies the joint realization and the posterior-mean formula. -/
def Coupling.of_iid {s b : Lp E 2 μ} {ρ σ r l c c' : ℝ} (ha : 0 < a)
    (G G' Z : Lp E 2 μ)
    {X N W : Ω → E} {Y : Ω → A} {F : A × E → E}
    (hX : HasLaw X (stdGaussian E) μ) (hN : HasLaw N (stdGaussian E) μ)
    (hi : IndepFun X N μ) (hY : HasLaw Y κ μ)
    (hYX : IndepFun Y (fun ω => (X ω, N ω)) μ)
    (h : r ^ 2 + l ^ 2 = 1) (hr : a * r = σ * Real.sqrt a)
    (hF : Measurable F) (hs : s =ᵐ[μ] fun ω => F (Y ω, r • X ω + l • N ω))
    (hG : G =ᵐ[μ] fun ω => c • X ω)
    (hZ : Z =ᵐ[μ] fun ω => (c * Real.sqrt a) • (r • X ω + l • N ω))
    (hW : HasLaw W (stdGaussian E) μ)
    (hind : IndepFun (fun ω => (Y ω, r • X ω + l • N ω)) W μ)
    (hG' : ⇑(G' - ρ • G) =ᵐ[μ] fun ω => c' • W ω)
    (hm : m ≤ m₀)
    (P : Submodule ℝ (Lp E 2 μ)) [P.HasOrthogonalProjection]
    (hsm : AEStronglyMeasurable[m] s μ)
    (hmean : P.starProjection (condExpL2 E ℝ hm Z) = a • s)
    {D : Fin ⌊a⌋₊ → Ω → Γ} {U : Ω → B} {Q d : Γ → E} {f : B × E → E}
    (hD : ∀ i, HasLaw (D i) ν μ) (hiD : iIndepFun D μ)
    (hU : HasLaw U η μ) (hUD : IndepFun U (fun ω i => D i ω) μ)
    (hQ : Measurable Q) (hd : Measurable d) (hf : Measurable f)
    (hs' : s =ᵐ[μ] fun ω => f (U ω, ∑ k, Q (D k ω)))
    (hd₂ : MemLp d 2 ν) (hzero : ∫ z, d z ∂ν = 0)
    (hB : (∫ z, ‖d z‖ ^ 2 ∂ν) ≤ R / v) (j : Fin ⌊a⌋₊)
    (hproj : ⇑(P.starProjection (b - G')) =ᵐ[μ] d ∘ D j) :
    Coupling s b ρ σ v a R where
  G := G
  G' := G'
  Z := Z
  score := projected_score hm ha P hsm hmean
  regress := regression hX hN hi hY hYX h hr hF hs hG hZ
  cross := noise_orthogonal hW hind hF hs hG'
  copies := by
    have hmem : s ∈ P := (P.smul_mem_iff ha.ne').mp
      (hmean ▸ P.starProjection_apply_mem _)
    have he : ⟪s, b - G'⟫ = ∫ ω, ⟪s ω, d (D j ω)⟫ ∂μ := by
      rw [projected_error P hmem, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hproj] with ω hω
      rw [hω, Function.comp_apply]
    rw [he]
    exact Copies.of_iid hD hiD hU hUD hQ hd hf hs' hd₂ hzero hB j

end Construction
end Letters.Heated
