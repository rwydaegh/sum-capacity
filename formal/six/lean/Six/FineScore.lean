import Six.HeatScore
import Six.FineGaussian

/-! Pairing an earlier relative score with a later one. Both scores
use standard Gaussian coordinates. The factors multiplying the scores
convert them to the units of the original observations. -/

noncomputable section

namespace Six.FineScore

open Letters Letters.Entropy Letters.ShiftLaw MeasureTheory ProbabilityTheory Finset Real
open Six.Heat Six.FineGaussian
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Law ι) (z : ι → E)

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

def rel (c d : ℝ) (y : E) := c • score q z y - d • y

def value (c d : ℝ) (i : ι) (x : E) := rel q z c d (z i + x)

def proxy (c d : ℝ) (i : ι) (x : E) := (c-d) • x - d • z i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rel_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} (hf : MemLp f 2 μ) (c d : ℝ) :
    MemLp (fun x => rel q z c d (f x)) 2 μ :=
  ((score_lp q z hf).const_smul c).sub (hf.const_smul d)

theorem value_lp (c d : ℝ) (i : ι) : MemLp (value q z c d i) 2 γ :=
  rel_lp q z ((memLp_const (z i)).add IsGaussian.memLp_two_id) c d

omit [Fintype ι] in
theorem proxy_lp (c d : ℝ) (i : ι) : MemLp (proxy z c d i) 2 γ :=
  ((IsGaussian.memLp_two_id (μ := γ)).const_smul (c - d)).sub (memLp_const _)

/-- Pairing with any observable test also permits replacing the
score by the standard noise. -/
theorem test (c d : ℝ) (g : E → E) (hg : ∀ i, MemLp (fun x => g (z i + x)) 2 γ) :
    (∑ i, q.prob i * ∫ x, ⟪value q z c d i x, g (z i + x)⟫ ∂γ) =
      ∑ i, q.prob i * ∫ x, ⟪proxy z c d i x, g (z i + x)⟫ ∂γ := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = c * ((∑ i, q.prob i * ∫ x, ⟪score q z (z i + x), g (z i + x)⟫ ∂γ) -
        ∑ i, q.prob i * ∫ x, ⟪x, g (z i + x)⟫ ∂γ) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← mul_sub, mul_left_comm c (q.prob i)]
      congr 1
      rw [← integral_sub (Heat.pair_int (value_lp q z c d i) (hg i))
          (Heat.pair_int (proxy_lp z c d i) (hg i)),
        ← integral_sub (Heat.pair_int (S_lp q z i) (hg i))
          (Heat.pair_int (show MemLp (fun x : E => x) 2 γ from IsGaussian.memLp_two_id) (hg i)), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [value, rel, proxy, inner_sub_left, real_inner_smul_left, inner_add_left]
      ring
    _ = 0 := by rw [test_score q z g hg, sub_self, mul_zero]

variable {a : ℝ}

private theorem rotate (ha : 0 < a) (ha' : a < 1)
    {g : E → E} (hg : MemLp g 2 γ) (c : ℝ) (m : E) :
    (∫ p, ⟪c • p.1 - m, g (turn a p)⟫ ∂γ₂) =
      ∫ x, ⟪(a * c) • x - m, g x⟫ ∂γ := by
  let b := √(1 - a ^ 2)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [show b ^ 2 = 1 - a ^ 2 from sq_sqrt (by nlinarith)]
    ring
  let T (p : E × E) := (turn a p, b • p.1 - a • p.2)
  have hT : HasLaw T γ₂ γ₂ :=
    Heated.rotation measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id) hab
  have hn : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  have hi : Integrable (fun p : E × E => ⟪(a * c) • p.1 - m, g p.1⟫) γ₂ :=
    (Heat.pair_int ((hn.const_smul (a * c)).sub (memLp_const m)) hg).comp_fst γ
  have hj : Integrable (fun p : E × E => ⟪g p.1, p.2⟫) γ₂ :=
    Heat.pair_int (hg.comp_fst γ) (hn.comp_snd γ)
  have hz : (∫ p : E × E, ⟪g p.1, p.2⟫ ∂γ₂) = 0 := by
    rw [integral_prod _ hj]
    simp_rw [integral_inner (hn.integrable (by simp)), integral_id_stdGaussian,
      inner_zero_right, integral_zero]
  calc
    _ = ∫ p : E × E, ⟪(a * c) • p.1 - m, g p.1⟫ + (b*c) * ⟪g p.1, p.2⟫ ∂γ₂ := by
      refine Eq.trans ?_ (hT.integral_comp (hi.fun_add (hj.const_mul (b*c))).aestronglyMeasurable)
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [T, Function.comp_apply]
      rw [real_inner_comm (b • p.1 - a • p.2) (g (turn a p))]
      change ⟪c • p.1 - m, g (turn a p)⟫ =
        ⟪(a * c) • (a • p.1 + b • p.2) - m, g (turn a p)⟫ +
          b * c * ⟪b • p.1 - a • p.2, g (turn a p)⟫
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      linear_combination -(c * ⟪p.1, g (turn a p)⟫) * hab
    _ = _ := by
      rw [integral_add hi (hj.const_mul _), integral_const_mul, hz, mul_zero, add_zero,
        integral_fun_fst (fun x => ⟪(a*c) • x - m, g x⟫), probReal_univ, one_smul]

omit [BorelSpace E] in
theorem freeze (H : ι → E × E → ℝ) (hi : ∀ i, Integrable (H i) γ₂) :
    (∑ i, q.prob i * ∫ p, H i p ∂γ₂) =
      ∫ w, ∑ i, q.prob i * ∫ x, H i (x,w) ∂γ ∂γ := by
  rw [integral_finsetSum _ (fun i _ => (hi i).integral_prod_right.const_mul (q.prob i))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_prod_symm _ (hi i), integral_const_mul]

private theorem test_later (ha : 0 < a) (ha' : a < 1) (c d C D : ℝ) :
    (∑ i, q.prob i * ∫ p, ⟪value q z c d i p.1, value q (a • z) C D i (turn a p)⟫ ∂γ₂) =
      ∑ i, q.prob i * ∫ p, ⟪proxy z c d i p.1, value q (a • z) C D i (turn a p)⟫ ∂γ₂ := by
  have hh (i : ι) : MemLp (fun p => value q (a • z) C D i (turn a p)) 2 γ₂ :=
    (value_lp q (a • z) C D i).comp_measurePreserving (turn_law ha ha')
  rw [freeze q _ (fun i => Heat.pair_int ((value_lp q z c d i).comp_fst γ) (hh i)),
    freeze q _ (fun i => Heat.pair_int ((proxy_lp z c d i).comp_fst γ) (hh i))]
  apply integral_congr_ae
  filter_upwards with w
  let g (y : E) := rel q (a • z) C D (a • y + √(1 - a ^ 2) • w)
  have hg (i : ι) : MemLp (fun x => g (z i + x)) 2 γ :=
    rel_lp q (a • z) ((((memLp_const (z i)).add IsGaussian.memLp_two_id).const_smul a).add
      (memLp_const (√(1 - a ^ 2) • w))) C D
  simpa only [g, smul_add, add_assoc, value, Pi.smul_apply, turn] using test q z c d g hg

/-- After adding independent Gaussian noise, the earlier relative
score pairs with the later one as the latter pairs with itself.
The conditions on the coefficients preserve both the letter and
noise terms in the regression. -/
theorem projection (ha : 0 < a) (ha' : a < 1) {c d C D : ℝ}
    (h₁ : a * (c - d) = C - D) (h₂ : D * a = d) :
    (∑ i, q.prob i * ∫ p, ⟪value q z c d i p.1, value q (a • z) C D i (turn a p)⟫ ∂γ₂) =
      ∑ i, q.prob i * ∫ x, ‖value q (a • z) C D i x‖ ^ 2 ∂γ := by
  have he := test q (a • z) C D (rel q (a • z) C D) (value_lp q (a • z) C D)
  change (∑ i, q.prob i * ∫ x, ⟪value q (a • z) C D i x, value q (a • z) C D i x⟫ ∂γ) =
      ∑ i, q.prob i * ∫ x, ⟪proxy (a • z) C D i x, value q (a • z) C D i x⟫ ∂γ at he
  simp_rw [real_inner_self_eq_norm_sq] at he
  rw [test_later q z ha ha', he]
  refine sum_congr rfl fun i _ => congrArg (q.prob i * ·) ?_
  have h := rotate ha ha' (value_lp q (a • z) C D i) (c - d) (d • z i)
  simpa only [proxy, Pi.smul_apply, smul_smul, h₁, h₂] using h

theorem value_mean (c d : ℝ) (hz : ∑ i, q.prob i • z i = 0) :
    (∑ i, q.prob i • ∫ x, value q z c d i x ∂γ) = 0 := by
  have he (i : ι) : (∫ x, value q z c d i x ∂γ) =
      c • (∫ x, score q z (z i + x) ∂γ) - d • z i := by
    have hi : Integrable (fun x => c • score q z (z i + x)) γ :=
      ((S_lp q z i).const_smul c).integrable (by simp)
    have hn : Integrable (fun x : E => x) γ := IsGaussian.integrable_id
    have hj : Integrable (fun x => d • (z i + x)) γ :=
      ((integrable_const (z i)).add hn).smul d
    unfold value rel
    rw [integral_sub hi hj, integral_smul, integral_smul, integral_add (integrable_const _) hn,
      integral_const, probReal_univ, one_smul, integral_id_stdGaussian, add_zero]
  simp_rw [he, smul_sub, smul_comm (q.prob _) c, smul_comm (q.prob _) d,
    sum_sub_distrib, ← smul_sum, score_mean, hz, smul_zero, sub_zero]

/-- At variance t, `value` in standard coordinates is the relative
score multiplied by the reference variance. -/
theorem value_energy {t B : ℝ} (ht : 0 < t) (hB : 0 < B) :
    (∑ i, q.prob i * ∫ x,
      ‖value q (units (√t) z) (B * (√t)⁻¹) (√t) i x‖ ^ 2 ∂γ) = B ^ 2 * J q z t B := by
  rw [← J_integral q z ht hB]
  simp only [value, rel, units, smul_add, smul_inv_smul₀ (sqrt_pos.mpr ht).ne', smul_smul]

theorem contraction {s t p ρ : ℝ} (hs : 0 < s) (hst : s < t)
    (hp : 0 ≤ p) (hρ : 0 ≤ ρ)
    (hm : let g := value q (units (√t) z) ((p+t) * (√t)⁻¹) (√t)
          (∑ i, q.prob i * ‖∫ x, g i x ∂γ‖ ^ 2) ≤
            ρ * ∑ i, q.prob i * ∫ x, ‖g i x‖ ^ 2 ∂γ) :
    (p+t)^2 * J q z t (p+t) ≤ (ρ + (1 - ρ) * (s/t)) * ((p+s)^2 * J q z s (p+s)) := by
  have ht := hs.trans hst
  have hs' := sqrt_pos.mpr hs
  have ht' := sqrt_pos.mpr ht
  have ha : 0 < √s / √t := by positivity
  have ha' : √s / √t < 1 := (div_lt_one ht').mpr (sqrt_lt_sqrt hs.le hst)
  have he : (√s / √t) • units (√s) z = units (√t) z := by
    funext i
    rw [Pi.smul_apply, units, units, smul_smul]
    congr 1
    field_simp
  have h₁ : √s / √t * ((p+s) * (√s)⁻¹ - √s) = (p+t) * (√t)⁻¹ - √t := by
    field_simp
    rw [sq_sqrt hs.le, sq_sqrt ht.le]
    ring
  have h₂ : √t * (√s / √t) = √s := by field_simp
  have hv := projection q (units (√s) z) ha ha' h₁ h₂
  rw [he] at hv
  have h := FineGaussian.projection q _ _ (value_lp q (units (√s) z) _ _)
    (value_lp q (units (√t) z) _ _) ha ha' hρ hm hv
  rw [value_energy q z ht (by positivity), value_energy q z hs (by positivity),
    div_pow, sq_sqrt hs.le, sq_sqrt ht.le] at h
  exact h

end Six.FineScore
