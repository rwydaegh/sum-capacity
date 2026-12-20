import Six.PathPairing
import Six.ScaledEntropy

/-! # The tangent step of the amplitude path

Each class uses a coupling of the noisy residual with a Gaussian at the
reference variance. The cross entropy is taken under the full Gaussian
mixture, so the score in the bound is the score available at the receiver.
-/

noncomputable section
namespace Six.PathFlow
open Letters Letters.Channel Letters.Channel.GaussianInputs Letters.Entropy
open Letters.ShiftLaw MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {t T b B u : ℝ}

def rowSquare (p : Law ι) (v : ι → Space n) (a m : Space n) (b T : ℝ) :=
  ∫ w, ‖(√T)⁻¹ • score p (units (√T) v) ((√T)⁻¹ • a+w) -
    b⁻¹ • (m+√T • w)‖^2 ∂stdGaussian (Space n)

theorem row (x : Word n) (p : Law ι) (v : ι → Space n) (a m : Space n)
    (ht : 0 < t) (hT : 0 < T) (hb : 0 < b) :
    ∃ r q : ℝ, 0 ≤ q ∧ q ≤ x.D t T ∧
      (∀ s : ℝ, 0 ≤ rowSquare p v a m b T * (s*s) + (2*r)*s + T*q) ∧
      2 * (∑ j, x.p.prob j * ∫ w, rowLoss p v a T (x.X j + w) ∂normal n t) ≤
        2 * (∫ w, rowLoss p v a T w ∂normal n T) +
          (x.energy + n*t - n*T) / b + (2*r+q) := by
  obtain ⟨c⟩ := coupling x ht hT
  let S := fun z : Pair n => offset p v a m b T z.2
  have hs : MemLp S 2 c.μ := c.offset_lp p v a m
  let d := fun z : Pair n => z.1 - z.2
  let r := ∫ z, ⟪S z, d z⟫ ∂c.μ
  let q := (∫ z, ‖d z‖^2 ∂c.μ) / T
  refine ⟨r,q, div_nonneg (integral_nonneg fun _ => sq_nonneg _) hT.le,c.cost,?_,?_⟩
  · intro s
    unfold rowSquare q
    rw [← c.offset_square p v a m hT, mul_div_cancel₀ _ hT.ne']
    exact c.quadratic hs s
  · have hm := measurable_rowLoss p v a T
    have h₁ : Integrable (fun z => rowLoss p v a T z.1) c.μ :=
      scaled_int (sqrt_pos.mpr hT) p v ((memLp_const a).add c.fst_lp)
    have h₂ : Integrable (fun z => rowLoss p v a T z.2) c.μ :=
      scaled_int (sqrt_pos.mpr hT) p v ((memLp_const a).add c.snd_lp)
    have hi := Heat.pair_int hs c.delta_lp
    have hj := Heat.pair_int (memLp_const m) c.delta_lp
    have hz := c.delta_lp.norm.integrable_sq
    have he := (c.fst_lp.norm.integrable_sq.sub' c.snd_lp.norm.integrable_sq).fun_add
      (hj.const_mul 2)
    have hr := ((h₂.const_mul 2).fun_add (he.div_const b)).fun_add
      ((hi.const_mul 2).fun_add (hz.div_const T))
    have h := integral_mono (h₁.const_mul 2) hr
      (fun z => pointwise p v a m hb hT z.1 z.2)
    rw [integral_const_mul, integral_add ((h₂.const_mul 2).fun_add (he.div_const b))
      ((hi.const_mul 2).fun_add (hz.div_const T)), integral_add (h₂.const_mul 2) (he.div_const b),
      integral_add (hi.const_mul 2) (hz.div_const T), integral_const_mul, integral_div,
      integral_const_mul, integral_div, c.correction m ht hT, c.fst_test hm h₁] at h
    have hsecond : (∫ z, rowLoss p v a T z.2 ∂c.μ) = ∫ y, rowLoss p v a T y ∂normal n T :=
      c.second.hasLaw.integral_comp hm.aestronglyMeasurable
    rw [hsecond] at h
    exact h

open Finset

private theorem average (p : Law ι) (F G e R D : ι → ℝ) (b T : ℝ)
    (h : ∀ i, ∃ r q : ℝ, 0 ≤ q ∧ q ≤ D i ∧
      (∀ s : ℝ, 0 ≤ R i * (s*s) + (2*r)*s + T*q) ∧
      2 * F i ≤ 2 * G i + e i / b + (2*r+q)) :
    ∃ r q : ℝ, 0 ≤ q ∧ r^2 ≤ (∑ i, p.prob i * R i) * T * q ∧
      q ≤ ∑ i, p.prob i * D i ∧
      2 * (∑ i, p.prob i * F i) ≤ 2 * (∑ i, p.prob i * G i) +
        (∑ i, p.prob i * e i) / b + (2*r+q) := by
  choose r q hn hd hp ht using h
  let r' := ∑ i, p.prob i * r i
  let q' := ∑ i, p.prob i * q i
  refine ⟨r',q',sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (hn i),?_,
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (p.nonneg i),?_⟩
  · have hh : ∀ s : ℝ, 0 ≤ (∑ i, p.prob i * R i) * (s*s) + (2*r')*s + T*q' := by
      intro s
      unfold r' q'
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_nonneg fun i _ => ?_
      exact (mul_nonneg (p.nonneg i) (hp i s)).trans_eq (by ring)
    have hh' := discrim_le_zero hh
    unfold discrim at hh'
    linarith only [hh']
  · unfold r' q'
    simp only [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi := mul_le_mul_of_nonneg_left (ht i) (p.nonneg i)
    simp only [div_eq_mul_inv] at hi ⊢
    linarith only [hi]

namespace Model
variable (d : Model n ι κ)

set_option maxHeartbeats 600000 in
/-- Conditional Gaussian transport and the entropy tangent at one point
of the amplitude path. The squared displacement q is normalized by T.
The signed pairing r uses the same score square that occurs in the
derivative of the Gaussian comparison. -/
theorem tangent (hB : 0 < B) (hu : 0 < u) (ht : 0 < t) (hT : 0 < T) :
    ∃ r q : ℝ, 0 ≤ q ∧ B * r^2 ≤ d.R B u T * T * q ∧ q ≤ d.D t T ∧
      Heat.H d.joint (d.centers u) t ≤ Heat.H d.p (d.star u) T +
        d.eZ t T / (B*u) + (2*r + q) := by
  let L := fun i => rowLoss d.p (d.star u) (d.star u i) T
  let F := fun i => ∑ j, (d.q i).prob j * ∫ w, L i (d.X i j + w) ∂normal n t
  let G := fun i => ∫ w, L i w ∂normal n T
  let e := fun i => Heat.moment (d.q i) (d.X i) t - n*T
  let W := fun i => rowSquare d.p (d.star u) (d.star u i) (u • d.Q i) (B*u) T
  let Drow := fun i => Heat.D (d.q i) (d.X i) t T
  have he (i : ι) : e i = (d.noiseWord i).energy + n*t - n*T := by
    unfold e Heat.moment
    rw [show Module.finrank ℝ (Space n) = n by simp [Space]]
    rfl
  have hd (i : ι) : Drow i = (d.noiseWord i).D t T := (Word.D_eq_heat (d.noiseWord i)).symm
  obtain ⟨r,q,hq,hr,hqd,hstep⟩ := average d.p F G e W Drow (B*u) T (by
    intro i
    rw [he, hd]
    exact row (d.noiseWord i) d.p (d.star u) (d.star u i) (u • d.Q i) ht hT (mul_pos hB hu))
  refine ⟨r,q,hq,?_,hqd,?_⟩
  · exact (mul_le_mul_of_nonneg_left hr hB.le).trans_eq (by rw [← mul_assoc, ← mul_assoc]; rfl)
  · have hl : scaledEntropy (√t) d.joint (d.centers u) ≤ ∑ i, d.p.prob i * F i := by
      refine (scaled_upper (sqrt_pos.mpr ht) (sqrt_pos.mpr hT) d.joint (d.centers u)
        d.p (d.star u)).trans_eq ?_
      rw [sq_sqrt ht.le, Fintype.sum_prod_type]
      simp only [joint, F, L, rowLoss, centers, mul_sum, mul_assoc, add_assoc]
    have hg : scaledEntropy (√T) d.p (d.star u) = ∑ i, d.p.prob i * G i := by
      rw [scaled_eq (sqrt_pos.mpr hT), sq_sqrt hT.le]
      rfl
    unfold Heat.H
    change _ ≤ _ - _ + (∑ i, d.p.prob i * e i) / (B*u) + (2*r+q)
    rw [hg]
    linarith only [hstep, hl]

end Model

end Six.PathFlow
