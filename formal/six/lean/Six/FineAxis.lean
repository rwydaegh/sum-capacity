import Six.FineRotation
import Six.FineCorrelation

/-! Projection of one relative-score component under a diagonal
increase of the noise covariance. The contraction step for unequal
ratios uses a common intermediate scaling of the final noise. -/

noncomputable section

namespace Six.FineAxis

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Finset Real
open FineRotation FineScore
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (k : κ) (q : Law ι) (z : ι → E)

def axis (c d : ℝ) (i : ι) (x : E) := proj e k (value q z c d i x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

def energy (c d : ℝ) := ∑ i, q.prob i * ∫ x, ‖axis e k q z c d i x‖ ^ 2 ∂γ

theorem axis_lp (c d : ℝ) (i : ι) : MemLp (axis e k q z c d i) 2 γ :=
  (value_lp q z c d i).continuousLinearMap_comp (proj e k)

private theorem test_axis (c d : ℝ) (g : E → E) (hg : ∀ i, MemLp (fun x => g (z i + x)) 2 γ) :
    (∑ i, q.prob i * ∫ x, ⟪axis e k q z c d i x, proj e k (g (z i + x))⟫ ∂γ) =
      ∑ i, q.prob i * ∫ x, ⟪proj e k (proxy z c d i x), proj e k (g (z i + x))⟫ ∂γ := by
  simp_rw [axis, proj_inner]
  exact test q z c d (fun y => proj e k (g y))
    (fun i => (hg i).continuousLinearMap_comp (proj e k))

variable {a b : κ → ℝ} (w : ι → E) {c d C D : ℝ}

private theorem test_later (h : ∀ i, (a i)^2 + (b i)^2 = 1)
    (hw : ∀ i, w i = diag e a (z i)) (c d C D : ℝ) :
    (∑ i, q.prob i * ∫ p, ⟪axis e k q z c d i p.1, axis e k q w C D i (mix e a b p)⟫ ∂γ₂) =
      ∑ i, q.prob i * ∫ p, ⟪proj e k (proxy z c d i p.1), axis e k q w C D i (mix e a b p)⟫ ∂γ₂ := by
  have hh (i : ι) : MemLp (fun p => axis e k q w C D i (mix e a b p)) 2 γ₂ :=
    (mix_law e h).memLp_comp (axis_lp e k q w C D i)
  have hp (i : ι) : MemLp (fun x => proj e k (proxy z c d i x)) 2 γ :=
    (proxy_lp z c d i).continuousLinearMap_comp (proj e k)
  rw [freeze q _ (fun i => Heat.pair_int ((axis_lp e k q z c d i).comp_fst γ) (hh i)),
    freeze q _ (fun i => Heat.pair_int ((hp i).comp_fst γ) (hh i))]
  apply integral_congr_ae
  filter_upwards with v
  let g (y : E) := rel q w C D (diag e a y + diag e b v)
  have hg (i : ι) : MemLp (fun x => g (z i + x)) 2 γ :=
    rel_lp q w ((((memLp_const (z i)).add IsGaussian.memLp_two_id).continuousLinearMap_comp
      (diag e a)).add (memLp_const (diag e b v))) C D
  simpa only [g, axis, value, mix, map_add, hw, add_assoc] using test_axis e k q z c d g hg

/-- The diagonal noise coupling uses the coefficient of coordinate k
when projecting the kth score component. -/
theorem projection (h : ∀ i, (a i)^2 + (b i)^2 = 1)
    (hw : ∀ i, w i = diag e a (z i))
    (h₁ : a k * (c - d) = C - D) (h₂ : D * a k = d) :
    (∑ i, q.prob i * ∫ p, ⟪axis e k q z c d i p.1, axis e k q w C D i (mix e a b p)⟫ ∂γ₂) =
      energy e k q w C D := by
  have he := test_axis e k q w C D (rel q w C D) (value_lp q w C D)
  change (∑ i, q.prob i * ∫ x, ⟪axis e k q w C D i x, axis e k q w C D i x⟫ ∂γ) =
      ∑ i, q.prob i * ∫ x, ⟪proj e k (proxy w C D i x), axis e k q w C D i x⟫ ∂γ at he
  simp_rw [real_inner_self_eq_norm_sq] at he
  rw [test_later e k q z w h hw, energy, he]
  refine sum_congr rfl fun i _ => congrArg (q.prob i * ·) ?_
  have ht := rotate_pair e k h (axis_lp e k q w C D i) (c - d) (d • z i)
  simpa only [proxy, hw, map_sub, map_smul, proj_diag, smul_smul, h₁, h₂] using ht

private theorem two_pair {f g : E → E} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ)
    (h : ∀ i, (a i)^2 + (b i)^2 = 1) :
    2 * (∫ p, ⟪f p.1, g (mix e a b p)⟫ ∂γ₂) ≤
      (∫ x, ‖f x‖ ^ 2 ∂γ) + ∫ x, ‖g x‖ ^ 2 ∂γ := by
  have hf' : MemLp (fun p : E × E => f p.1) 2 γ₂ := hf.comp_fst γ
  have hg' : MemLp (fun p => g (mix e a b p)) 2 γ₂ := (mix_law e h).memLp_comp hg
  have he : (∫ p : E × E, ‖g (mix e a b p)‖ ^ 2 ∂γ₂) = ∫ x, ‖g x‖ ^ 2 ∂γ :=
    (mix_law e h).integral_comp hg.norm.integrable_sq.aestronglyMeasurable
  have ht : (∫ p : E × E, ‖f p.1‖ ^ 2 ∂γ₂) = ∫ x, ‖f x‖ ^ 2 ∂γ :=
    measurePreserving_fst.hasLaw.integral_comp hf.norm.integrable_sq.aestronglyMeasurable
  rw [← he, ← ht, ← integral_add hf'.norm.integrable_sq hg'.norm.integrable_sq,
    ← integral_const_mul]
  refine integral_mono ((Heat.pair_int hf' hg').const_mul 2)
    (hf'.norm.integrable_sq.add hg'.norm.integrable_sq) fun p => ?_
  have hi := sq_nonneg ‖f p.1 - g (mix e a b p)‖
  rw [norm_sub_sq_real] at hi
  linarith only [hi]

/-- Without a correlation assumption, projection alone gives
nonincrease of each scaled score energy. -/
theorem decrease (h : ∀ i, (a i)^2 + (b i)^2 = 1)
    (hw : ∀ i, w i = diag e a (z i))
    (h₁ : a k * (c - d) = C - D) (h₂ : D * a k = d) :
    energy e k q w C D ≤ energy e k q z c d := by
  have he : 2 * energy e k q w C D ≤ energy e k q z c d + energy e k q w C D := by
    conv_lhs => rw [← projection e k q z w h hw h₁ h₂]
    rw [energy, energy, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm 2, ← mul_add]
    exact mul_le_mul_of_nonneg_left (two_pair e
      (axis_lp e k q z c d i) (axis_lp e k q w C D i) h) (q.nonneg i)
  linarith only [he]

private theorem mean_zero (C D : ℝ) (hw : ∑ i, q.prob i • w i = 0) :
    (∑ i, q.prob i • ∫ x, axis e k q w C D i x ∂γ) = 0 := by
  have he (i : ι) : (∫ x, axis e k q w C D i x ∂γ) =
      proj e k (∫ x, value q w C D i x ∂γ) :=
    (proj e k).integral_comp_comm ((value_lp q w C D i).integrable (by simp))
  simp_rw [he, ← map_smul, ← map_sum, value_mean q w _ _ hw, map_zero]

/-- For a common ratio r of initial to final standard deviations, the
squared contraction factor improves to ρ + (1 - ρ)r². -/
theorem common {r ρ : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hw : ∀ i, w i = r • z i)
    (h₁ : r * (c - d) = C - D) (h₂ : D * r = d)
    (hρ : 0 ≤ ρ) (hz : ∑ i, q.prob i • w i = 0) (hm : Heat.Correlation q w ρ) :
    energy e k q w C D ≤ (ρ + (1 - ρ) * r ^ 2) * energy e k q z c d := by
  have h : ∀ _i : κ, r^2 + √(1 - r^2)^2 = 1 := by
    intro i
    rw [sq_sqrt (by nlinarith : 0 ≤ 1 - r^2)]
    ring
  have he : ∀ i, w i = diag e (fun _ => r) (z i) := by
    intro i
    rw [diag_const, hw]
  have hp := projection e k q z w (a := fun _ => r) (b := fun _ => √(1 - r^2)) h he h₁ h₂
  simp only [mix, diag_const] at hp
  exact FineGaussian.projection q _ _ (axis_lp e k q z c d) (axis_lp e k q w C D)
    hr hr' hρ (hm (fun y => proj e k (rel q w C D y)) (axis_lp e k q w C D)
      (mean_zero e k q w C D hz)) hp

end Six.FineAxis
