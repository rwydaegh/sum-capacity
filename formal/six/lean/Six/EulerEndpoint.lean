import Six.PathFlow
import Six.SplitInfo
import Six.WeakSync
import Six.EulerWeight
import Six.FineTensor

/-! A pair of independently labelled words gives a single amplitude
path. At one endpoint the observation law recovers the original output.
At the other endpoint the interfering signal is the conditional mean,
so its energy correction is exactly the one in the weak comparison. -/

noncomputable section

namespace Six.Word

open Letters Letters.Channel Letters.Entropy Six.Label Real Finset Set
open scoped RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {α β : Type} [Fintype α] [Fintype β]

/-- Word of conditional means for a finite public label. -/
def meanWord (s : Split x.p α) : Word n where
  I := α
  space := ⊤
  p := s.weight
  X := x.μ s
  centered := by
    simp only [μ, Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, s.mix, x.centered]

private theorem fiber_energy (s : Split x.p α) (i : α) :
    (x.fiber s i).energy = (∑ j, (s.post i).prob j * ‖x.X j‖^2) - ‖x.μ s i‖^2 := by
  have he : ∑ j, (s.post i).prob j * ⟪x.X j, x.μ s i⟫ = ‖x.μ s i‖^2 := by
    simp_rw [← real_inner_smul_left, ← sum_inner]
    exact real_inner_self_eq_norm_sq _
  change (∑ j, (s.post i).prob j * ‖x.X j - x.μ s i‖^2) = _
  simp only [norm_sub_sq_real, mul_add, mul_sub, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, (s.post i).total, one_mul, mul_left_comm _ (2:ℝ), ← mul_sum, he]
  ring

theorem meanWord_energy (s : Split x.p α) :
    (x.meanWord s).energy + ∑ i, s.weight.prob i * (x.fiber s i).energy = x.energy := by
  change (∑ i, s.weight.prob i * ‖x.μ s i‖^2) + _ = _
  simp only [x.fiber_energy, mul_sub, sum_sub_distrib, add_sub_cancel]
  rw [show x.energy = ∑ i, x.p.prob i * ‖x.X i‖^2 from rfl]
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, s.mix]

private def amp (a : ℝ) : Word n where
  I := x.I
  p := x.p
  X i := a • x.X i
  centered := by
    simp only [smul_comm _ a, ← Finset.smul_sum, x.centered, smul_zero]

/-- The first index selects the two labels, and the second selects the
two original letters from the corresponding posteriors. -/
def eulerModel (s : Split x.p α) (t : Split y.p β) (a : ℝ) :
    PathFlow.Model n (α × β) (x.I × y.I) where
  p := ShiftLaw.mix s.weight t.weight
  q l := ((x.fiber s l.1).join (y.fiber t l.2) a).p
  V l := x.μ s l.1
  Q l := a • y.μ t l.2
  X l := ((x.fiber s l.1).join (y.fiber t l.2) a).X
  centered l := ((x.fiber s l.1).join (y.fiber t l.2) a).centered

variable (s : Split x.p α) (t : Split y.p β) {a g P q B η E' : ℝ}

theorem euler_D (a r T : ℝ) :
    (x.eulerModel y s t a).D r T =
      ∑ i, s.weight.prob i * ∑ j, t.weight.prob j *
        ((x.fiber s i).join (y.fiber t j) a).D r T := by
  simp only [PathFlow.Model.D, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, D_eq_heat]
  rfl

theorem euler_eZ (ha : a^2 = g) (hq : q+g*(1+q) = g*B) :
    (x.eulerModel y s t a).eZ g (g*B) = x.err s q + g*y.err t q := by
  have he (i : α) (j : β) :
      Heat.moment ((x.eulerModel y s t a).q (i,j)) ((x.eulerModel y s t a).X (i,j)) g =
      (x.fiber s i).energy + g*(y.fiber t j).energy + n*g := by
    rw [← ha, ← energy_join]
    simp only [Heat.moment, Space, finrank_euclideanSpace_fin]
    rfl
  rw [PathFlow.Model.eZ, Fintype.sum_prod_type, ← hq]
  simp only [he]
  change ∑ i, ∑ j, s.weight.prob i * t.weight.prob j *
    ((x.fiber s i).energy + g*(y.fiber t j).energy + n*g - n*(q+g*(1+q))) = _
  have ei (i : α) : ∑ j, t.weight.prob j *
      ((x.fiber s i).energy + g*(y.fiber t j).energy + n*g - n*(q+g*(1+q))) =
      (x.fiber s i).energy + g*y.err t q - n*q := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      mul_left_comm _ g, ← mul_sum, ← sum_mul, t.weight.total, one_mul, err]
    ring
  simp only [mul_assoc (s.weight.prob _), ← mul_sum, ei]
  simp only [mul_sub, mul_add,
    sum_add_distrib, sum_sub_distrib, ← sum_mul, s.weight.total, one_mul, err]
  ring

private theorem amp_energy (a : ℝ) : (x.amp a).energy = a^2*x.energy := by
  change (∑ i, x.p.prob i * ‖a • x.X i‖ ^2) = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, energy,
    mul_left_comm _ (a^2), ← mul_sum]

private theorem euler_Q2 (a : ℝ) :
    (x.eulerModel y s t a).Q2 = ((y.meanWord t).amp a).energy := by
  rw [PathFlow.Model.Q2, Fintype.sum_prod_type]
  change (∑ i, ∑ j, s.weight.prob i * t.weight.prob j * ‖a • y.μ t j‖^2) = _
  simp only [mul_assoc, ← mul_sum, ← sum_mul, s.weight.total, one_mul]
  rfl

theorem euler_moment (ha : a^2 = g) (hg : 0 < g) (hA : q+g*(1+q) = g*B)
    (hB' : B = q+g+g^2*P) (hy : y.energy ≤ n*(g*P)) :
    (x.eulerModel y s t a).eZ g (g*B) + (x.eulerModel y s t a).eQ B (g*B) ≤ x.err s q := by
  rw [x.euler_eZ y s t ha hA, PathFlow.Model.eQ, x.euler_Q2, amp_energy, ha]
  unfold err
  have he := y.meanWord_energy t
  rw [← hA, hB']
  linarith only [mul_le_mul_of_nonneg_left hy hg.le, congrArg (g * ·) he]

private theorem model_marginal (a : ℝ) (ij : x.I × y.I) :
    (∑ l, (x.eulerModel y s t a).joint.prob (l,ij)) = (x.join y a).p.prob ij := by
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, (s.weight.prob i * t.weight.prob j) *
    ((s.post i).prob ij.1 * (t.post j).prob ij.2)) = x.p.prob ij.1 * y.p.prob ij.2
  simp only [mul_mul_mul_comm (s.weight.prob _) (t.weight.prob _), ← mul_sum, ← sum_mul,
    s.mix, t.mix]

private theorem model_centers (a : ℝ) (l : α × β) (ij : x.I × y.I) :
    (x.eulerModel y s t a).centers 1 (l,ij) = (x.join y a).X ij := by
  change x.μ s l.1 + (1:ℝ) • a • y.μ t l.2 +
    (x.X ij.1 - x.μ s l.1 + a • (y.X ij.2 - y.μ t l.2)) = x.X ij.1 + a • y.X ij.2
  rw [one_smul, smul_sub]
  abel

theorem euler_H (a r : ℝ) :
    Heat.H (x.eulerModel y s t a).joint ((x.eulerModel y s t a).centers 1) r =
      (x.join y a).H r := by
  let d := x.eulerModel y s t a
  have hpdf : ShiftLaw.scaledPdf (√r) d.joint (d.centers 1) =
      ShiftLaw.scaledPdf (√r) (x.join y a).p (x.join y a).X := by
    funext z
    unfold ShiftLaw.scaledPdf Entropy.pdf Score.density
    congr 1
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun ij _ => ?_
    simp only [Score.component, weight, ShiftLaw.units, d, x.model_centers, ← sum_mul,
      ← sum_div, x.model_marginal]
  simp only [Heat.H, H, ShiftLaw.scaledEntropy, show x.eulerModel y s t a = d from rfl, hpdf,
    Space, finrank_euclideanSpace_fin]

open PathFlow

theorem euler_start (ha : a^2 = g) (hg : 0 < g) (hB : 0 < B) (hA : q+g*(1+q) = g*B)
    (hB' : B = q+g+g^2*P) (hy : y.energy ≤ n*(g*P)) :
    (x.join y a).H g - n*log B - x.err s q/B ≤ (x.eulerModel y s t a).f B g 1 := by
  have he := div_le_div_of_nonneg_right (x.euler_moment y s t ha hg hA hB' hy) hB.le
  rw [add_div] at he
  rw [PathFlow.Model.f, actual_one, x.euler_H, correction, mul_one, one_mul]
  linarith only [he]

/-- At the comparison endpoint the reference for the two interfering
components is B times the amplitude. -/
theorem euler_star (a : ℝ) (hg : 0 < g) (hgη : g ≤ η) (hη : η ≤ 1/32) (hB : 0 < B) :
    let τ := B*(1-2*η)*exp (-(1-2*η)*(1-g))
    (x.eulerModel y s t a).fstar B g (1-2*η) ≤ (x.meanWord s).H τ - n*log τ := by
  let ℓ := 1-2*η
  have hlu : ℓ ∈ Icc (1-2*η) 1 := ⟨le_rfl, by unfold ℓ; linarith⟩
  obtain ⟨hl, _, hd⟩ := PathFlow.positive hB hg hgη hη hlu
  have hm : 0 < B-g*B := sub_pos.mpr (mul_lt_of_lt_one_left hB (by linarith))
  rw [target_eq] at hd
  have hs := WeakSync.euler (x.meanWord s) ((y.meanWord t).amp a) hB hm hl hd
  have hτ : -ℓ*(B-g*B)/B = -ℓ*(1-g) := by field_simp
  dsimp only at hs
  rw [hτ] at hs
  have he : Heat.H (x.eulerModel y s t a).p ((x.eulerModel y s t a).star ℓ) (target B g ℓ) =
      ((x.meanWord s).join ((y.meanWord t).amp a) ℓ).H (B*ℓ-(B-g*B)*ℓ^2) := by
    rw [target_eq]
    simp only [Heat.H, H, Space, finrank_euclideanSpace_fin]
    rfl
  change (x.eulerModel y s t a).fstar B g ℓ ≤
    (x.meanWord s).H (B*ℓ*exp (-ℓ*(1-g))) - n*log (B*ℓ*exp (-ℓ*(1-g)))
  rw [PathFlow.Model.fstar, he, correction, zero_div, add_zero, PathFlow.Model.eQ, x.euler_Q2]
  linarith only [hs]

/-- Uniform extra heat throughout the interval on which the residual
is coupled to the Gaussian. -/
theorem euler_extra {u : ℝ} (hg : 0 < g) (hgη : g ≤ η) (hη : η ≤ 1/32) (hB : 0 < B)
    (hu : u ∈ Icc (1-2*η) (1-η)) :
    B*η/2 ≤ target B g u - g*B := by
  have he : target B g u - g*B = B*((1-u)*((1-g)*u-g)) := by rw [target_eq]; ring
  have hx : 1/2 ≤ (1-g)*u-g := by
    have hu' : u ≤ 1 := by linarith only [hu.2,hg,hgη]
    linarith only [mul_le_mul_of_nonneg_left hu' hg.le, hu.1, hgη, hη]
  rw [he, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_eq_mul_inv η 2).trans_le
    (mul_le_mul (by linarith only [hu.2]) (by linarith only [hx]) (by norm_num)
      (by linarith only [hu.2,hg,hgη]))) hB.le

theorem euler_late (a : ℝ) (hg : 0 < g) (hgη : g ≤ η) (hη : η ≤ 1/32)
    (hB : 0 < B) (hA : q+g*(1+q) = g*B)
    (hlate : ∀ r : ℝ, B*η/2 ≤ r → ∑ i, s.weight.prob i * ∑ j, t.weight.prob j *
      ((x.fiber s i).join (y.fiber t j) a).D (g+r) (q+g*(1+q)+r) ≤ E') :
    ∀ u ∈ Icc (1-2*η) (1-η),
      (x.eulerModel y s t a).D (actual B g u) (target B g u) ≤ E' := by
  intro u hu
  have he := hlate _ (euler_extra hg hgη hη hB hu)
  rw [hA, add_sub_cancel] at he
  rw [x.euler_D]
  exact he

/-- Gaussian replacement for one receiver. The only required heat
estimate concerns the divergence of its two conditional residuals
after at least `B*η/2` extra variance. No spectral bound is used. -/
theorem euler_endpoint (ha : a^2 = g) (hg : 0 < g) (hgη : g ≤ η) (hη : η ≤ 1/32)
    (hB : 0 < B) (hA : q+g*(1+q) = g*B) (hB' : B = q+g+g^2*P)
    (hy : y.energy ≤ n*(g*P))
    (hlate : ∀ r : ℝ, B*η/2 ≤ r → ∑ i, s.weight.prob i * ∑ j, t.weight.prob j *
      ((x.fiber s i).join (y.fiber t j) a).D (g+r) (q+g*(1+q)+r) ≤ E') :
    let τ := B*(1-2*η)*exp (-(1-2*η)*(1-g))
    (x.join y a).H g ≤ n*log B + x.err s q/B + (x.meanWord s).H τ - n*log τ +
      576*((g+η)*g*(x.pairD y s t a g q) + E') := by
  have he : (x.eulerModel y s t a).D g (g*B) ≤ x.pairD y s t a g q := by
    rw [← hA, x.euler_D]
    exact le_rfl
  have hp := (x.eulerModel y s t a).bound hB hg hgη hη he
    (x.euler_late y s t a hg hgη hη hB hA hlate)
  have hl := x.euler_start y s t ha hg hB hA hB' hy
  have hr := x.euler_star y s t a hg hgη hη hB
  dsimp only at hr ⊢
  linarith only [hp, hl, hr]

end Six.Word
namespace Six.Euler

open Letters Letters.ShiftLaw Label Real Finset

variable {n : ℕ} {a g P q ξ η r δ ρ : ℝ} {α β : Type} [Fintype α] [Fintype β]

/-- At every comparison time, combine the two noisy class observations
before applying relative entropy decay. -/
theorem Window.late_pair (w : Window g P q ξ η r δ ρ) (x y : Word n)
    (s : Split x.p α) (t : Split y.p β) (ha : a^2 = g)
    (hx : ∀ i, NoGain (units (√r) x.X) (1+δ) (s.post i))
    (hy : ∀ j, NoGain (units (√r) y.X) (1+δ) (t.post j))
    (z : ℝ) (hz : B g P q*η/2 ≤ z) :
    ∑ i, s.weight.prob i * ∑ j, t.weight.prob j *
      ((x.fiber s i).join (y.fiber t j) a).D (g+z) (q+g*(1+q)+z) ≤
      ρ*g*(x.pairD y s t a g q) := by
  have hg := w.hg
  have hq := w.pos
  have hη := hg.trans_le w.small
  have hry : r ≤ (1+a^2)*r := by rw [ha]; linarith only [mul_pos hg w.hr]
  have hyt : (1+a^2)*r ≤ g+z := by
    have hg' : g ≤ 1 := by linarith only [w.small,w.small']
    linarith only [ha, congrArg (· * r) ha, hg, hz, w.heat,
      mul_le_mul_of_nonneg_right w.large hη.le, mul_le_mul_of_nonneg_right hg' w.hr.le]
  have hA : q+g*q+g ≤ 5000*g := by
    linarith only [w.upper, hg, mul_le_mul_of_nonneg_left w.one hg.le]
  rw [Word.pairD, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (s.weight.nonneg i)
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (t.weight.nonneg j)
  have hc := Heat.Correlation.join _ _ a w.hr w.hd.le
    (class_correlation x s w.hd hx i) (class_correlation y t w.hd hy j)
  rw [show q+g*(1+q)+z = q+g*q+(g+z) by ring, show q+g*(1+q) = q+g*q+g by ring]
  exact w.toSmooth.late _ (by positivity) hA hry hyt hc

/-- Comparison with the conditional mean of the intended user, valid
for every pair of labels satisfying the fine correlation criterion. -/
theorem Window.endpoint (w : Window g P q ξ η r δ ρ) (x y : Word n)
    (s : Split x.p α) (t : Split y.p β) (ha : a^2 = g) (hy : y.energy ≤ n*(g*P))
    (hx : ∀ i, NoGain (units (√r) x.X) (1+δ) (s.post i))
    (hy' : ∀ j, NoGain (units (√r) y.X) (1+δ) (t.post j)) :
    (x.join y a).H g ≤ n*log (B g P q) + x.err s q / B g P q +
      (x.meanWord s).H (tau g (B g P q) η) - n*log (tau g (B g P q) η) +
      576*(g+η+ρ)*g*x.pairD y s t a g q := by
  have he := x.euler_endpoint y s t ha w.hg w.small (by linarith only [w.small'])
    (B_pos w.hg w.power w.pos) w.both rfl hy (w.late_pair x y s t ha hx hy')
  dsimp only at he
  unfold tau
  linarith only [he]

end Six.Euler
