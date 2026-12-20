import Six.Basic
import Six.Curve
import Six.Tie
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Derivatives of stationary prices. A scalar path may vary both multipliers
and all four powers. The power velocities cancel separately for each phase. -/
noncomputable section
namespace Six

open Real Filter
open scoped Topology

section Logarithms

variable {f q : ℝ → ℝ} {a b u : ℝ}

private theorem log_ratio (hf : HasDerivAt f a u) (hq : HasDerivAt q b u)
    (hx : f u ≠ 0) (hy : q u ≠ 0) :
    HasDerivAt (fun x => log (f x / q x)) (a / f u - b / q u) u := by
  refine ((hf.fun_div hq hy).log (div_ne_zero hx hy)).congr_deriv ?_
  field_simp

end Logarithms

section Low

variable {g : ℝ} {a p s : ℝ → ℝ} {a' p' s' u : ℝ}

/-- The stationary private power can move with the slope. -/
theorem hasDerivAt_WL (ha : HasDerivAt a a' u) (hp : HasDerivAt p p' u)
    (hK : (1+g)*p u+g ≠ 0) (hC : 1+p u ≠ 0)
    (h : a u*g*((1+g)*p u+g)*(1+p u) = 1) :
    HasDerivAt (fun x => WL g (a x) (p x)) (-2*g*p u*a') u := by
  have hd := log_ratio ((hp.const_mul (1+g)).add_const g) (hp.const_add 1) hK hC
  refine ((hd.sub ((ha.mul_const g).mul hp)).const_mul 2).congr_deriv ?_
  have he : (1+g)*p' / ((1+g)*p u+g) - p' / (1+p u) = a u*g*p' := by
    field_simp
    linear_combination -p' * h
  rw [he]
  ring

theorem hasDerivAt_solo (ha : HasDerivAt a a' u) (hs : HasDerivAt s s' u)
    (h : s u = 1/a u-g^2) (ha0 : a u ≠ 0) :
    HasDerivAt (fun x => solo g (a x) (s x)) (-s u*a') u := by
  have he : s u + g^2 = (a u)⁻¹ := by rw [h, sub_add_cancel, one_div]
  refine (((hs.add_const (g^2)).log (he.trans_ne (inv_ne_zero ha0))).sub
    (ha.mul hs)).congr_deriv ?_
  rw [he, div_inv_eq_mul]
  ring

theorem hasDerivAt_WL_id (hp : HasDerivAt p p' u)
    (hK : (1+g)*p u+g ≠ 0) (hC : 1+p u ≠ 0)
    (h : u*g*((1+g)*p u+g)*(1+p u) = 1) :
    HasDerivAt (fun x => WL g x (p x)) (-2*g*p u) u := by
  simpa only [mul_one] using hasDerivAt_WL (hasDerivAt_id' u) hp hK hC h

theorem hasDerivAt_solo_id (hs : HasDerivAt s s' u)
    (h : s u = 1/u-g^2) (hu : u ≠ 0) :
    HasDerivAt (fun x => solo g x (s x)) (-s u) u := by
  simpa only [mul_one] using hasDerivAt_solo (hasDerivAt_id' u) hs h hu

end Low

/-- The nonvanishing conditions needed for the logarithmic derivatives.
They also allow a neighborhood of the graph at zero gain. -/
structure Regular (g z r s t : ℝ) : Prop where
  z_ne : Z g z r ≠ 0
  k_ne : K g z ≠ 0
  noise_ne : 1+g*r ≠ 0
  signal_ne : 1+(1+g)*r ≠ 0
  zs_ne : Zs g s t ≠ 0
  s_ne : s+g ≠ 0
  sg_ne : s+g^2 ≠ 0
  st_ne : s+g+t ≠ 0

theorem Regular.of_nonneg {g z r s t : ℝ}
    (hg : 0 ≤ g) (hz : 0 < z) (hr : 0 ≤ r) (hs : 0 < s) (ht : 0 ≤ t) :
    Regular g z r s t := by
  constructor <;> first | positivity | unfold Z; positivity | unfold K; positivity | unfold Zs; positivity

section Prices

variable {g a h z r s t : ℝ → ℝ} {dg da dh dz dr ds dt u : ℝ}

private theorem log_four {A B C D : ℝ → ℝ} {a b c d : ℝ}
    (hA : HasDerivAt A a u) (hB : HasDerivAt B b u)
    (hC : HasDerivAt C c u) (hD : HasDerivAt D d u)
    (A₁ : A u ≠ 0) (B₁ : B u ≠ 0) (C₁ : C u ≠ 0) (D₁ : D u ≠ 0) :
    HasDerivAt (fun x => log (A x * B x / (C x * D x)))
      (a/A u + b/B u - (c/C u + d/D u)) u := by
  refine (log_ratio (hA.fun_mul hB) (hC.fun_mul hD)
    (mul_ne_zero A₁ B₁) (mul_ne_zero C₁ D₁)).congr_deriv ?_
  congr 1 <;> field_simp

private theorem dZ (hg : HasDerivAt g dg u) (hz : HasDerivAt z dz u) (hr : HasDerivAt r dr u) :
    HasDerivAt (fun x => Z (g x) (z x) (r x))
      (dz + (dg * (1+r u) + g u * dr)) u :=
  hz.add (hg.mul (hr.const_add 1))

private theorem dK (hg : HasDerivAt g dg u) (hz : HasDerivAt z dz u) :
    HasDerivAt (fun x => K (g x) (z x))
      (2*g u*dg + (dg * z u + (1+g u) * dz)) u := by
  refine ((hg.pow 2).add ((hg.const_add 1).mul hz)).congr_deriv ?_
  norm_num

private theorem dZs (hg : HasDerivAt g dg u) (hs : HasDerivAt s ds u)
    (ht : HasDerivAt t dt u) :
    HasDerivAt (fun x => Zs (g x) (s x) (t x))
      (ds + (2*g u*dg * (1+t u) + g u^2 * dt)) u := by
  refine (hs.add ((hg.pow 2).mul (ht.const_add 1))).congr_deriv ?_
  norm_num

theorem hasDerivAt_JA (hg : HasDerivAt g dg u) (hz : HasDerivAt z dz u)
    (hr : HasDerivAt r dr u)
    (hK : K (g u) (z u) ≠ 0) (hZ : Z (g u) (z u) (r u) ≠ 0)
    (hR : 1+(1+g u)*r u ≠ 0) :
    HasDerivAt (fun x => JA (g x) (z x) (r x))
      (2 * ((2*g u*dg + (dg*z u + (1+g u)*dz))/K (g u) (z u) +
        (dg*r u + (1+g u)*dr)/(1+(1+g u)*r u) -
        2*(dz + (dg * (1+r u) + g u * dr))/Z (g u) (z u) (r u))) u := by
  simp only [JA, sq]
  have h₁ := dZ hg hz hr
  refine ((log_four (dK hg hz) (((hg.const_add 1).fun_mul hr).const_add 1)
    h₁ h₁ hK hR hZ hZ).const_mul 2).congr_deriv ?_
  ring

theorem hasDerivAt_JS (hg : HasDerivAt g dg u) (hs : HasDerivAt s ds u)
    (ht : HasDerivAt t dt u)
    (hU : s u+g u+t u ≠ 0) (hV : s u+g u^2 ≠ 0) (hS : s u+g u ≠ 0)
    (hZ : Zs (g u) (s u) (t u) ≠ 0) :
    HasDerivAt (fun x => JS (g x) (s x) (t x))
      ((ds+dg+dt)/(s u+g u+t u) + (ds+2*g u*dg)/(s u+g u^2) -
        ((ds+dg)/(s u+g u) + (ds+(2*g u*dg*(1+t u)+g u^2*dt))/Zs (g u) (s u) (t u))) u := by
  refine (log_four ((hs.fun_add hg).fun_add ht) (hs.fun_add (hg.pow 2))
    (hs.fun_add hg) (dZs hg hs ht) hU hV hS hZ).congr_deriv ?_
  norm_num

end Prices

/-- Partial derivatives of the prices with respect to gain, keeping
the multipliers and powers fixed. -/
def gainA (g h z r : ℝ) :=
  2 * ((1-2*g*h)*(1+r)/Z g z r - r/(1+g*r) +
    g*h*((2*g+z)/K g z + r/(1+(1+g)*r))) + h*JA g z r

def gainS (g a h s t : ℝ) :=
  (1-g*h)*(2*g*(1+t))/Zs g s t +
    g*h*(1/(s+g+t) + 2*g/(s+g^2) - 1/(s+g)) + h*JS g s t - a*t

section Envelope

variable {g a h z r s t : ℝ → ℝ} {dg da dh dz dr ds dt u : ℝ}

theorem hasDerivAt_WA {S T : ℝ} (hg : HasDerivAt g dg u)
    (ha : HasDerivAt a da u) (hh : HasDerivAt h dh u)
    (hz : HasDerivAt z dz u) (hr : HasDerivAt r dr u)
    (h₀ : Stationary (g u) (a u) (h u) (z u) (r u) S T)
    (hn : Regular (g u) (z u) (r u) S T) :
    HasDerivAt (fun x => WA (g x) (a x) (h x) (z x) (r x))
      (dg * gainA (g u) (h u) (z u) (r u) - 2*z u*da + g u*JA (g u) (z u) (r u)*dh) u := by
  have hd := log_ratio (dZ hg hz hr) ((hg.fun_mul hr).const_add 1) hn.z_ne hn.noise_ne
  have hj := hasDerivAt_JA hg hz hr hn.k_ne hn.z_ne hn.signal_ne
  refine (((hd.const_mul 2).add ((hg.fun_mul hh).mul hj)).sub
    ((ha.const_mul 2).mul hz)).congr_deriv ?_
  unfold gainA
  linear_combination -2 * dz * h₀.z_eq - 2 * g u * dr * h₀.r_eq

theorem hasDerivAt_WS {Z₀ R : ℝ} (hg : HasDerivAt g dg u)
    (ha : HasDerivAt a da u) (hh : HasDerivAt h dh u)
    (hs : HasDerivAt s ds u) (ht : HasDerivAt t dt u)
    (h₀ : Stationary (g u) (a u) (h u) Z₀ R (s u) (t u))
    (hn : Regular (g u) Z₀ R (s u) (t u)) :
    HasDerivAt (fun x => WS (g x) (a x) (h x) (s x) (t x))
      (dg * gainS (g u) (a u) (h u) (s u) (t u) - (s u+g u*t u)*da +
        g u*JS (g u) (s u) (t u)*dh) u := by
  have hd := (dZs hg hs ht).log hn.zs_ne
  have hj := hasDerivAt_JS hg hs ht hn.st_ne hn.sg_ne hn.s_ne hn.zs_ne
  refine ((hd.add ((hg.fun_mul hh).mul hj)).sub
    (ha.mul (hs.fun_add (hg.fun_mul ht)))).congr_deriv ?_
  unfold gainS
  linear_combination -ds * h₀.s_eq - g u * dt * h₀.t_eq

end Envelope

section TiedPrices

variable {g a h z r s t θ m : ℝ}

/-- The fourth sum rate is the line of slope a through the two equal
prices. Only the two tie equations are needed for this identity. -/
theorem Tie.mixedRate_eq (H : Tie g θ a h z r s t) :
    mixedRate g θ z r s t = -log g + a * middle θ z s g t + WA g a h z r / 2 := by
  have hp := H.price
  unfold WA WS at hp
  unfold mixedRate middle WA
  linear_combination -θ/2 * hp - g*h/2 * H.common

theorem slope_pos {da dh : ℝ}
    (hg : 0 < g) (hgap : s+g*t < 2*z) (hJ : JA g z r < JS g s t)
    (hh : dh < 0) (he : (2*z-s-g*t)*da = g*(JA g z r-JS g s t)*dh) :
    0 < da := by
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*z-s-g*t by linarith only [hgap])
  rw [he]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hg (sub_neg.mpr hJ)) hh

end TiedPrices

section Path

variable {g a h z r s t θ : ℝ → ℝ} {dg da dh dz dr ds dt u : ℝ}

theorem price_motion (hg : HasDerivAt g dg u)
    (ha : HasDerivAt a da u) (hh : HasDerivAt h dh u)
    (hz : HasDerivAt z dz u) (hr : HasDerivAt r dr u)
    (hs : HasDerivAt s ds u) (ht : HasDerivAt t dt u)
    (h₀ : Stationary (g u) (a u) (h u) (z u) (r u) (s u) (t u))
    (hn : Regular (g u) (z u) (r u) (s u) (t u))
    (hp : ∀ᶠ x in 𝓝 u, WA (g x) (a x) (h x) (z x) (r x) =
        WS (g x) (a x) (h x) (s x) (t x)) :
    (2*z u-s u-g u*t u)*da =
      dg * (gainA (g u) (h u) (z u) (r u) - gainS (g u) (a u) (h u) (s u) (t u)) +
        g u*(JA (g u) (z u) (r u)-JS (g u) (s u) (t u))*dh := by
  have hA := hasDerivAt_WA hg ha hh hz hr h₀ hn
  have hS := hasDerivAt_WS hg ha hh hs ht h₀ hn
  have he := hA.unique (hS.congr_of_eventuallyEq hp)
  linarith only [he]

end Path

section Fixed

variable {g : ℝ} {a h z r s t θ : ℝ → ℝ} {da dh dz dr ds dt dm u : ℝ}

theorem slope_motion
    (ha : HasDerivAt a da u) (hh : HasDerivAt h dh u)
    (hz : HasDerivAt z dz u) (hr : HasDerivAt r dr u)
    (hs : HasDerivAt s ds u) (ht : HasDerivAt t dt u)
    (hn : Regular g (z u) (r u) (s u) (t u))
    (H : ∀ᶠ x in 𝓝 u, Tie g (θ x) (a x) (h x) (z x) (r x) (s x) (t x)) :
    (2*z u-s u-g*t u)*da = g*(JA g (z u) (r u)-JS g (s u) (t u))*dh := by
  simpa only [zero_mul, zero_add] using price_motion (hasDerivAt_const u g) ha hh hz hr hs ht
    H.self_of_nhds.toStationary hn (H.mono fun _ hT => hT.price)

theorem hasDerivAt_tie
    (ha : HasDerivAt a da u) (hh : HasDerivAt h dh u)
    (hz : HasDerivAt z dz u) (hr : HasDerivAt r dr u)
    (hs : HasDerivAt s ds u) (ht : HasDerivAt t dt u)
    (hn : Regular g (z u) (r u) (s u) (t u))
    (H : ∀ᶠ x in 𝓝 u, Tie g (θ x) (a x) (h x) (z x) (r x) (s x) (t x)) :
    HasDerivAt (fun x => WA g (a x) (h x) (z x) (r x))
      (-2*middle (θ u) (z u) (s u) g (t u)*da) u := by
  have he := slope_motion ha hh hz hr hs ht hn H
  have hT := H.self_of_nhds
  refine (hasDerivAt_WA (hasDerivAt_const u g) ha hh hz hr hT.toStationary hn).congr_deriv ?_
  unfold middle
  linear_combination -θ u * he + g*dh * hT.common

/-- This chain rule works for any differentiable parametrization of
the budget. The weight itself need not be differentiated. -/
theorem hasDerivAt_mixedRate
    (ha : HasDerivAt a da u) (hh : HasDerivAt h dh u)
    (hz : HasDerivAt z dz u) (hr : HasDerivAt r dr u)
    (hs : HasDerivAt s ds u) (ht : HasDerivAt t dt u)
    (hn : Regular g (z u) (r u) (s u) (t u))
    (H : ∀ᶠ x in 𝓝 u, Tie g (θ x) (a x) (h x) (z x) (r x) (s x) (t x))
    (hm : HasDerivAt (fun x => middle (θ x) (z x) (s x) g (t x)) dm u) :
    HasDerivAt (fun x => mixedRate g (θ x) (z x) (r x) (s x) (t x)) (a u*dm) u := by
  have hd := hasDerivAt_tie ha hh hz hr hs ht hn H
  refine (((((ha.fun_mul hm).const_add (-log g)).fun_add (hd.div_const 2))).congr_deriv
    ?_).congr_of_eventuallyEq (H.mono fun _ hT => hT.mixedRate_eq)
  ring

end Fixed

section Tangent

variable {g m α p s : ℝ}

theorem hasDerivAt_noise (hg : 0 < g) (hm : 0 ≤ m) :
    HasDerivAt (fun y => noise g (y/g^2))
      (1 / (g*((1+g)*(m/g)+g)*(1+m/g))) m := by
  have hd := (hasDerivAt_id' m).div_const (g^2)
  have he := hd.fun_div ((hd.const_mul g).const_add 1) (by dsimp; positivity)
  refine ((he.const_add 1).log (by dsimp; positivity)).congr_deriv ?_
  field_simp
  ring

/-- Both stationary powers give the same derivative in scaled power. -/
theorem low_tangent (hg : 0 < g) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hstat : α*g*((1+g)*p+g)*(1+p) = 1) (hsolo : s = 1/α-g^2) :
    HasDerivAt (fun y => noise g (y/g^2)) α (g*p) ∧
    HasDerivAt (fun y => division (y/g^2)) α (s/2) := by
  constructor
  · refine (hasDerivAt_noise hg (mul_nonneg hg.le hp)).congr_deriv ?_
    rw [mul_div_cancel_left₀ p hg.ne', div_eq_iff (by positivity)]
    linear_combination -hstat
  · refine (hasDerivAt_division hg (by positivity : 0 ≤ s/2)).congr_deriv ?_
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), hsolo, sub_add_cancel,
      one_div, one_div, inv_inv]

theorem noise_slope_strictAnti (hg : 0 < g) :
    StrictAntiOn (deriv (fun y => noise g (y/g^2))) (Set.Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  have hy : 0 ≤ y := hx.trans hxy.le
  rw [(hasDerivAt_noise hg hx).deriv, (hasDerivAt_noise hg hy).deriv]
  apply one_div_lt_one_div_of_lt (by positivity)
  gcongr

end Tangent

section Contact

variable {α h z r s t : Plane → ℝ} {g θ : ℝ}

private theorem slice {f : Plane → ℝ} (hf : ContDiffAt ℝ 1 f (g,θ)) :
    HasDerivAt (fun v => f (g,v)) (deriv (fun v => f (g,v)) θ) θ := by
  have hd : HasDerivAt (fun v => f (g,v)) (fderiv ℝ f (g,θ) (0,1)) θ :=
    hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq θ
      ((hasDerivAt_const _ g).prodMk (hasDerivAt_id' θ)) rfl
  exact hd.differentiableAt.hasDerivAt

namespace Admissible

variable (A : Admissible α h z r s t g)

include A

theorem nonzero (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    Regular g (z (g,θ)) (r (g,θ)) (s (g,θ)) (t (g,θ)) := by
  have hr := A.r_pos θ hθ
  have hz : 0 < z (g,θ) :=
    (mul_nonneg (sq_nonneg _) hr.le).trans_lt (A.r_lt θ hθ)
  exact Regular.of_nonneg A.pos.le hz hr.le (A.s_pos θ hθ) (A.t_nonneg θ hθ)

theorem slope_eq (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    (2*z (g,θ)-s (g,θ)-g*t (g,θ)) * deriv (fun v => α (g,v)) θ =
      g * (JA g (z (g,θ)) (r (g,θ)) - JS g (s (g,θ)) (t (g,θ))) *
        deriv (fun v => h (g,v)) θ := by
  obtain ⟨ha, hh, hz, hr, hs, ht⟩ := A.regular θ hθ
  exact slope_motion (θ := id) (slice ha) (slice hh) (slice hz) (slice hr)
    (slice hs) (slice ht) (A.nonzero hθ) (A.tie_near θ hθ)

theorem slope_pos (hθ : θ ∈ Set.Icc (0:ℝ) 1) : 0 < deriv (fun v => α (g,v)) θ :=
  Six.slope_pos A.pos (A.gap θ hθ) (A.ja_lt_js θ hθ) (A.dh θ hθ) (A.slope_eq hθ)

theorem slope_strictMono : StrictMonoOn (fun v => α (g,v)) (Set.Icc (0:ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_
    (fun _ hx => A.slope_pos (interior_subset hx))
  exact fun v hv => (slice (A.regular v hv).1).continuousAt.continuousWithinAt

theorem price_deriv (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun v => WA g (α (g,v)) (h (g,v)) (z (g,v)) (r (g,v)))
      (-2*budget z s t g θ*deriv (fun v => α (g,v)) θ) θ := by
  obtain ⟨ha, hh, hz, hr, hs, ht⟩ := A.regular θ hθ
  have hd := hasDerivAt_tie (θ := id) (slice ha) (slice hh) (slice hz) (slice hr)
    (slice hs) (slice ht) (A.nonzero hθ) (A.tie_near θ hθ)
  exact hd

theorem rate_deriv (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun v => mixedRate g v (z (g,v)) (r (g,v)) (s (g,v)) (t (g,v)))
      (α (g,θ) * deriv (budget z s t g) θ) θ := by
  obtain ⟨ha, hh, hz, hr, hs, ht⟩ := A.regular θ hθ
  exact hasDerivAt_mixedRate (θ := id) (slice ha) (slice hh) (slice hz) (slice hr)
    (slice hs) (slice ht) (A.nonzero hθ) (A.tie_near θ hθ)
    (differentiableAt_of_deriv_ne_zero (A.dm θ hθ).ne).hasDerivAt

end Admissible

end Contact

section Zero

/-- At zero gain the power velocities and the velocity of the second
multiplier disappear from the price difference. -/
theorem gain_difference_zero {E H : ℝ} (he : 1 < E) (hh : 0 < H) :
    gainA 0 H E (H/(1-E⁻¹)-1) - gainS 0 E⁻¹ H E (E*(H-1)) =
      1-H + H*log (H/(E-1)^2) := by
  have hp := sub_pos.mpr he
  have he' : 0 < E := by linarith
  have hv : 1-E⁻¹ = (E-1)/E := by rw [sub_div, div_self he'.ne', one_div]
  have hA : E * (1 + (H/(1-E⁻¹)-1)) / E^2 = H/(E-1) := by
    rw [hv]
    field_simp
    ring
  have hS : (E+E*(H-1))*E / (E*E) = H := by field_simp; ring
  have ha : JA 0 E (H/(1-E⁻¹)-1) = 2*(log H - log (E-1)) := by
    simp only [JA, K, Z, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, zero_add, one_mul, zero_mul, hA, log_div hh.ne' hp.ne']
  have hs : JS 0 E (E*(H-1)) = log H := by
    simp only [JS, Zs, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, zero_mul, hS]
  have hr : (1 + (H/(1-E⁻¹)-1))/E - (H/(1-E⁻¹)-1) = 1-H := by
    rw [hv]
    field_simp
    ring
  rw [gainA, gainS, ha, hs, log_div hh.ne' (pow_ne_zero _ hp.ne'), log_pow]
  simp only [Nat.cast_ofNat, Z, zero_mul, mul_zero, sub_zero, add_zero, zero_add, one_mul,
    div_one, zero_div, hr]
  field_simp
  ring

private theorem initial_regular {E H : ℝ} (he : 1 < E) (hh : 0 < H) :
    Regular 0 E (H/(1-E⁻¹)-1) E (E*(H-1)) := by
  have he' : 0 < E := by linarith
  have hv : 0 < 1-E⁻¹ := by rw [sub_pos, ← one_div, div_lt_one he']; exact he
  have ht : E+E*(H-1) = E*H := by ring
  constructor <;> simp [Z, K, Zs, ht, he'.ne', hh.ne', hv.ne']

private theorem along_gain {f : Plane → ℝ} {θ : ℝ} (hf : ContDiffAt ℝ 1 f (0,θ)) :
    HasDerivAt (fun v => f (v,θ)) (deriv (fun v => f (v,θ)) 0) 0 := by
  have hd : HasDerivAt (fun v => f (v,θ)) (fderiv ℝ f (0,θ) (1,0)) 0 :=
    hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ θ)) rfl
  exact hd.differentiableAt.hasDerivAt

variable {α h z r s t : Plane → ℝ} {θ : ℝ}

theorem Curve.gain_slope (C : Curve α h z r s t) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    exp 1 * deriv (fun v => α (v,θ)) 0 =
      1-h0 θ + h0 θ*log (h0 θ/(exp 1-1)^2) := by
  have hnear : ∀ᶠ v : ℝ in 𝓝 0,
      Tie v θ (α (v,θ)) (h (v,θ)) (z (v,θ)) (r (v,θ)) (s (v,θ)) (t (v,θ)) := by
    have hu : Tendsto (fun v => (v,θ)) (𝓝 (0:ℝ)) (𝓝 (mixBase θ)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (hu.eventually (C.regular θ hθ)).mono fun _ hv => hv.2.2.2.2.2.2
  obtain ⟨ha, hh, hz, hr, hs, ht, _⟩ := (C.regular θ hθ).self_of_nhds
  obtain ⟨ha₀, hh₀, hz₀, hr₀, hs₀, ht₀⟩ := (C.initial θ hθ).self_of_nhds
  have he : 1 < exp 1 := by linarith [exp_one_gt_two]
  have hh' : 0 < h0 θ := exp_pos _
  have hn : Regular 0 (z (0,θ)) (r (0,θ)) (s (0,θ)) (t (0,θ)) := by
    rw [hz₀, hr₀, hs₀, ht₀]
    exact initial_regular he hh'
  have hdiff := price_motion (hasDerivAt_id' 0) (along_gain ha) (along_gain hh)
    (along_gain hz) (along_gain hr) (along_gain hs) (along_gain ht)
    hnear.self_of_nhds.toStationary hn (hnear.mono fun _ hv => hv.price)
  simp only [ha₀, hh₀, hz₀, hr₀, hs₀, ht₀, zero_mul, sub_zero, one_mul, add_zero,
    gain_difference_zero he hh'] at hdiff
  linear_combination hdiff

end Zero

section Shifts

open Set

variable {α h z r s t : Plane → ℝ}

private theorem constant_right {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0)
    (h₀ : f 0 = 1) (hf : ∀ᶠ g in 𝓝[>] (0:ℝ), f g = 1) : a = 0 := by
  have he : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) a (Ioi 0) 0 :=
    hd.hasDerivWithinAt.congr_of_eventuallyEq
      (show (fun _ => (1 : ℝ)) =ᶠ[𝓝[>] 0] f from hf.mono fun _ h => h.symm) h₀.symm
  simpa only [derivWithin_fun_const, Pi.zero_apply] using (he.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm

private theorem left_gain (C : Curve α h z r s t) :
    exp 1 * deriv (fun v => α (v,1)) 0 = -2 * log (exp 1 - 1) := by
  have he : 0 < exp 1 - 1 := by linarith [exp_one_gt_two]
  rw [C.gain_slope (right_mem_Icc.mpr zero_le_one),
    show h0 1 = 1 by simp [h0], log_div one_ne_zero (pow_ne_zero _ he.ne'),
    log_one, log_pow]
  push_cast
  ring

private theorem right_gain (C : Curve α h z r s t) :
    exp 1 * deriv (fun v => α (v,0)) 0 =
      2 - exp 1 - (exp 1-1) * log (exp 1-1) := by
  have he : 0 < exp 1 - 1 := by linarith [exp_one_gt_two]
  have hv : h0 0 = exp 1-1 := by
    unfold h0
    rw [show 2*(1-(0:ℝ))/(2-0) = 1 by norm_num, one_mul, exp_log he]
  rw [C.gain_slope (left_mem_Icc.mpr zero_le_one), hv,
    log_div he.ne' (pow_ne_zero _ he.ne'), log_pow]
  push_cast
  ring

theorem Curve.left_shift (C : Curve α h z r s t) :
    HasDerivAt (fun g => budget z s t g 1) (exp 1 * log (exp 1-1)) 0 := by
  have hθ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨ha, _, _, _, hs, ht, _⟩ := (C.regular 1 hθ).self_of_nhds
  obtain ⟨ha₀, _, _, _, hs₀, ht₀⟩ := (C.initial 1 hθ).self_of_nhds
  have he := (exp_pos 1).ne'
  have hder := (along_gain ha).fun_mul ((along_gain hs).fun_add ((hasDerivAt_id' 0).pow 2))
  have hd := constant_right hder (by simp [ha₀, hs₀, he]) (by
    filter_upwards [C.admissible] with g A
    have hg := A.pos
    have hp := A.s_pos 1 hθ
    have ht1 := A.t_nonneg 1 hθ
    have hα := ((A.tie 1 hθ).left_edge hg.le A.lt_one hp
      (by positivity) (by unfold Zs; positivity)).2.2.1
    exact (eq_div_iff (by positivity : s (g,1)+g^2 ≠ 0)).mp hα)
  simp only [ha₀, hs₀, Pi.pow_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, mul_zero, zero_mul] at hd
  have hds := congrArg (exp 1 * ·) hd
  rw [mul_add, ← mul_assoc _ (_⁻¹), mul_inv_cancel₀ he, one_mul, mul_zero] at hds
  have ht0 : t (0,1) = 0 := by simp [ht₀, h0]
  have h := ((along_gain hs).fun_add ((hasDerivAt_id' 0).fun_mul (along_gain ht))).div_const 2
  simp only [budget, middle, sub_self, zero_mul, zero_add, one_div, inv_mul_eq_div]
  refine h.congr_deriv ?_
  rw [ht0]
  linear_combination hds / 2 - (exp 1 / 2) * left_gain C

theorem Curve.right_shift (C : Curve α h z r s t) :
    HasDerivAt (fun g => budget z s t g 0)
      (exp 1 * ((exp 1-1) * log (exp 1-1) - 2)) 0 := by
  have hθ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨ha, _, hz, hr, _, _, _⟩ := (C.regular 0 hθ).self_of_nhds
  obtain ⟨ha₀, _, hz₀, hr₀, _, _⟩ := (C.initial 0 hθ).self_of_nhds
  have he := (exp_pos 1).ne'
  have hr0 : r (0,0) = exp 1-1 := by
    have hp : 0 < exp 1-1 := by linarith [exp_one_gt_two]
    have hv : h0 0 = exp 1-1 := by
      unfold h0
      rw [show 2*(1-(0:ℝ))/(2-0) = 1 by norm_num, one_mul, exp_log hp]
    rw [hr₀, hv, show 1 - (exp 1)⁻¹ = (exp 1-1)/exp 1 by rw [sub_div, div_self he, one_div]]
    field_simp
  have hi := hasDerivAt_id' (0:ℝ)
  have hder := (along_gain ha).fun_mul
    (((hi.fun_mul (along_gain hr)).const_add 1).fun_mul (dK hi (along_gain hz)))
  have hd := constant_right hder (by simp [K, ha₀, hz₀, he]) (by
    filter_upwards [C.admissible] with g A
    have hg := A.pos
    have hp := A.r_pos 0 hθ
    have hα := ((A.tie 0 hθ).right_edge hg.le A.lt_one hp.le (A.r_lt 0 hθ)).2.2.2.2.1
    have hz' : 0 < z (g,0) := (mul_nonneg (sq_nonneg g) hp.le).trans_lt (A.r_lt 0 hθ)
    exact (eq_div_iff (by unfold K; positivity : (1+g*r (g,0))*K g (z (g,0)) ≠ 0)).mp hα)
  simp only [ha₀, hz₀, hr0, K, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_add,
    one_mul, mul_zero, zero_mul] at hd
  have hdz := congrArg (exp 1 * ·) hd
  rw [mul_add, ← mul_assoc _ (_⁻¹), mul_inv_cancel₀ he, one_mul, mul_zero] at hdz
  simp only [budget, middle, sub_zero, one_mul, zero_div, zero_mul, add_zero]
  refine (along_gain hz).congr_deriv ?_
  linear_combination hdz - exp 1 * right_gain C

end Shifts

namespace Admissible

open Set

variable {α h z r s t : Plane → ℝ} {g θ : ℝ} (A : Admissible α h z r s t g)

include A

theorem budget_pos (hθ : θ ∈ Icc (0:ℝ) 1) : 0 < budget z s t g θ := by
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine lt_of_lt_of_le ?_ (A.strictAnti.antitoneOn hθ h₁ hθ.2)
  have he := (A.t_zero 1 h₁).mpr rfl
  have hs := A.s_pos 1 h₁
  simp only [budget, middle, he, mul_zero, sub_self, zero_mul, zero_add, add_zero]
  positivity

private theorem left_identity :
    α (g,1) = 1/(2*budget z s t g 1 + g^2) ∧
    mixedRate g 1 (z (g,1)) (r (g,1)) (s (g,1)) (t (g,1)) =
      division (budget z s t g 1 / g^2) := by
  have hv : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hg := A.pos
  have hs := A.s_pos 1 hv
  have ht := A.t_nonneg 1 hv
  have hT := A.tie 1 hv
  have hu : 0 < s (g,1)+g+t (g,1) := by positivity
  have hw : 0 < Zs g (s (g,1)) (t (g,1)) := by unfold Zs; positivity
  obtain ⟨_, hm, ha, _⟩ := hT.left_edge hg.le A.lt_one hs hu hw
  refine ⟨?_, (hT.left_join hg A.lt_one hs hu hw).1⟩
  rw [ha, budget, hm, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem slope_gap_deriv (hθ : θ ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun v => α (g,v) - 1/(2*budget z s t g v + g^2))
      (deriv (fun v => α (g,v)) θ + 2/(2*budget z s t g θ+g^2)^2 *
        deriv (budget z s t g) θ) θ := by
  have hm := (differentiableAt_of_deriv_ne_zero (A.dm θ hθ).ne).hasDerivAt
  have hp := A.budget_pos hθ
  have hd := ((hm.const_mul 2).add_const (g^2)).inv (by dsimp; positivity)
  simp_rw [one_div]
  refine ((slice (A.regular θ hθ).1).sub hd).congr_deriv ?_
  ring

variable (sep : ∀ v ∈ Icc (0:ℝ) 1, deriv (fun w => α (g,w)) v +
    2/(2*budget z s t g v+g^2)^2 * deriv (budget z s t g) v < 0)

include sep

theorem division_slope_lt (hθ : θ ∈ Ico (0:ℝ) 1) :
    1/(2*budget z s t g θ+g^2) < α (g,θ) := by
  have hanti : StrictAntiOn (fun v => α (g,v) - 1/(2*budget z s t g v+g^2)) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
    · exact fun _ hv => (A.slope_gap_deriv hv).continuousAt.continuousWithinAt
    · intro v hv
      have h := interior_subset hv
      exact (A.slope_gap_deriv h).deriv.trans_lt (sep v h)
  have hu := hanti (Ico_subset_Icc_self hθ) (right_mem_Icc.mpr zero_le_one) hθ.2
  dsimp only at hu
  rw [A.left_identity.1, sub_self] at hu
  exact sub_pos.mp hu

/-- On the middle branch, the difference between the two rates decreases
strictly with the fraction of the exchanged pair. It vanishes at one. -/
theorem division_lt_mixedRate (hθ : θ ∈ Ico (0:ℝ) 1) :
    division (budget z s t g θ / g^2) <
      mixedRate g θ (z (g,θ)) (r (g,θ)) (s (g,θ)) (t (g,θ)) := by
  let D v := mixedRate g v (z (g,v)) (r (g,v)) (s (g,v)) (t (g,v)) -
    division (budget z s t g v / g^2)
  have hd (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      HasDerivAt D ((α (g,v) - 1/(2*budget z s t g v+g^2)) * deriv (budget z s t g) v) v := by
    have hm := (differentiableAt_of_deriv_ne_zero (A.dm v hv).ne).hasDerivAt
    rw [sub_mul]
    exact (A.rate_deriv hv).sub ((hasDerivAt_division A.pos (A.budget_pos hv).le).comp v hm)
  have hanti : StrictAntiOn D (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt) ?_
    intro v hv
    have h := interior_subset hv
    rw [(hd v h).deriv]
    rw [interior_Icc] at hv
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (A.division_slope_lt sep ⟨hv.1.le,hv.2⟩)) (A.dm v h)
  have hu := hanti (Ico_subset_Icc_self hθ) (right_mem_Icc.mpr zero_le_one) hθ.2
  unfold D at hu
  rw [A.left_identity.2, sub_self] at hu
  exact sub_pos.mp hu

end Admissible

section Curvature

open Set

variable {α h z r s t : Plane → ℝ} {g θ : ℝ}

/-- The factor left after dividing the curvature by g is continuous
through gain zero. The definition itself has no division by g. -/
private def factor (h z r s t : Plane → ℝ) (p : Plane) :=
  ((JA p.1 (z p) (r p) - JS p.1 (s p) (t p)) * fderiv ℝ h p (0,1)) /
    ((2*z p - s p - p.1*t p) * fderiv ℝ (fun u : Plane => budget z s t u.1 u.2) p (0,1))

private theorem theta_deriv {f : Plane → ℝ} (hf : ContDiffAt ℝ 1 f (g,θ)) :
    deriv (fun v => f (g,v)) θ = fderiv ℝ f (g,θ) (0,1) :=
  (hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq θ
    ((hasDerivAt_const _ g).prodMk (hasDerivAt_id' θ)) rfl).deriv

private theorem smooth_power {u : Plane} (hz : ContDiffAt ℝ 1 z u)
    (hs : ContDiffAt ℝ 1 s u) (ht : ContDiffAt ℝ 1 t u) :
    ContDiffAt ℝ 1 (fun p : Plane => budget z s t p.1 p.2) u :=
  ((contDiffAt_const.sub contDiffAt_snd).mul hz).add
    ((contDiffAt_snd.div_const 2).mul (hs.add (contDiffAt_fst.mul ht)))

private theorem curvature_factor (A : Admissible α h z r s t g) (hθ : θ ∈ Icc (0:ℝ) 1) :
    deriv (fun v => α (g,v)) θ / deriv (budget z s t g) θ = g * factor h z r s t (g,θ) := by
  obtain ⟨_, hh, hz, _, hs, ht⟩ := A.regular θ hθ
  have hm := smooth_power hz hs ht
  have hv : 0 < 2*z (g,θ)-s (g,θ)-g*t (g,θ) := by linarith only [A.gap θ hθ]
  have hdm := (A.dm θ hθ).ne
  have hd : deriv (budget z s t g) θ =
      fderiv ℝ (fun p : Plane => budget z s t p.1 p.2) (g,θ) (0,1) := theta_deriv hm
  rw [factor, ← theta_deriv hh, ← hd]
  field_simp
  linear_combination A.slope_eq hθ

private theorem factor_continuous {p : Plane}
    (hh : ContDiffAt ℝ 1 h p) (hz : ContDiffAt ℝ 1 z p)
    (hr : ContDiffAt ℝ 1 r p) (hs : ContDiffAt ℝ 1 s p) (ht : ContDiffAt ℝ 1 t p)
    (hn : Regular p.1 (z p) (r p) (s p) (t p))
    (hgap : 2*z p - s p - p.1*t p ≠ 0)
    (hm : fderiv ℝ (fun u : Plane => budget z s t u.1 u.2) p (0,1) ≠ 0) :
    ContinuousAt (factor h z r s t) p := by
  have hc : ContinuousAt (fun u => JA u.1 (z u) (r u)) p := by
    have hu := hz.continuousAt
    have hv := hr.continuousAt
    have ha := mul_ne_zero hn.k_ne hn.signal_ne
    have hb := pow_ne_zero 2 hn.z_ne
    have hd := div_ne_zero ha hb
    unfold JA K Z
    fun_prop (disch := first | exact hd | exact hb)
  have hc' : ContinuousAt (fun u => JS u.1 (s u) (t u)) p := by
    have hu := hs.continuousAt
    have hv := ht.continuousAt
    have ha := mul_ne_zero hn.st_ne hn.sg_ne
    have hb := mul_ne_zero hn.s_ne hn.zs_ne
    have hd := div_ne_zero ha hb
    unfold JS Zs
    fun_prop (disch := first | exact hd | exact hb)
  have hd := (hh.continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const (y := ((0,1) : Plane)))
  have he := ((smooth_power hz hs ht).continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const (y := ((0,1) : Plane)))
  exact ((hc.sub hc').mul hd).div
    ((((continuousAt_const.mul hz.continuousAt).sub hs.continuousAt).sub
      (continuousAt_fst.mul ht.continuousAt)).mul he) (mul_ne_zero hgap hm)

private theorem factor_base (C : Curve α h z r s t) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ContinuousAt (factor h z r s t) (mixBase θ) := by
  obtain ⟨_, hh, hz, hr, hs, ht, _⟩ := (C.regular θ hθ).self_of_nhds
  obtain ⟨_, _, hz₀, hr₀, hs₀, ht₀⟩ := (C.initial θ hθ).self_of_nhds
  apply factor_continuous hh hz hr hs ht
  · rw [mixBase, hz₀, hr₀, hs₀, ht₀]
    exact initial_regular (by linarith [exp_one_gt_two] : 1 < exp 1)
      (show 0 < h0 θ from exp_pos _)
  · simp only [mixBase, hz₀, hs₀, zero_mul, sub_zero]
    linarith [exp_pos 1]
  · have hb : budget z s t 0 =ᶠ[𝓝 θ] fun v => exp 1 * (1-v/2) := by
      filter_upwards [C.initial θ hθ] with v hv
      rw [budget, middle, hv.2.2.1, hv.2.2.2.2.1]
      ring
    have M := ((((hasDerivAt_id' θ).div_const 2).const_sub 1).const_mul (exp 1)).congr_of_eventuallyEq hb
    have hd : deriv (budget z s t 0) θ =
        fderiv ℝ (fun u : Plane => budget z s t u.1 u.2) (0,θ) (0,1) :=
      theta_deriv (smooth_power hz hs ht)
    rw [mixBase, ← hd, M.deriv]
    linarith [exp_pos 1]

/-- At every fraction the derivative of the price with respect to the
scaled power is bounded by the same constant times the gain. -/
theorem Curve.curvature_bound (C : Curve α h z r s t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc (0:ℝ) 1,
      |deriv (fun v => α (g,v)) θ / deriv (budget z s t g) θ| ≤ B*g := by
  let D := factor h z r s t
  have hc : ContinuousOn (fun θ => |D (mixBase θ)|) (Icc (0:ℝ) 1) := by
    intro θ hθ
    have hu : ContinuousAt mixBase θ := continuousAt_const.prodMk continuousAt_id
    exact ((factor_base C hθ).abs.comp hu).continuousWithinAt
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image hc
  let B := |b| + 1
  have hu : ∀ᶠ g : ℝ in 𝓝 0, ∀ θ ∈ Icc (0:ℝ) 1, |D (g,θ)| < B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    have hl : |D (mixBase θ)| < B := (hb (mem_image_of_mem _ hθ)).trans_lt
      (lt_add_of_le_of_pos (le_abs_self b) zero_lt_one)
    exact (factor_base C hθ).abs.eventually_lt continuousAt_const hl
  refine ⟨B, by unfold B; positivity, ?_⟩
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, C.admissible] with g h A
  intro θ hθ
  rw [curvature_factor A hθ, abs_mul, abs_of_pos A.pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (h θ hθ).le A.pos.le

end Curvature

section Endpoints

open Set Asymptotics
open scoped ContDiff

private theorem analytic_error {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ ω f 0) (h0 : f 0 = a) (hd : HasDerivAt f b 0) :
    (fun g => f g - (a+b*g)) =O[𝓝[>] 0] fun g => g^2 := by
  have hs : Tendsto (fun g : ℝ => g^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hid.pow 2
    · filter_upwards [self_mem_nhdsWithin] with g hg
      exact sq_pos_of_pos (show 0 < g from hg)
  refine ((LowContact.sqrt_expansion hf h0 hd).comp_tendsto hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with g hg
  simp only [Function.comp_apply, Real.sqrt_sq (le_of_lt hg)]

/-- Both contact budgets have quadratic remainders for the analytic
family of stationary solutions. -/
theorem Curve.expansions {α h z r s t : Plane → ℝ} (C : Curve α h z r s t)
    (hz : ContDiffAt ℝ ω z (0,0)) (hs : ContDiffAt ℝ ω s (0,1))
    (ht : ContDiffAt ℝ ω t (0,1)) :
    ((fun g => budget z s t g 1 - (exp 1/2 + exp 1 * log (exp 1-1) * g)) =O[𝓝[>] 0]
      fun g => g^2) ∧
    ((fun g => budget z s t g 0 - (exp 1 + exp 1 * ((exp 1-1) * log (exp 1-1) - 2) * g))
      =O[𝓝[>] 0] fun g => g^2) := by
  have hv (θ : ℝ) : ContDiffAt ℝ ω (fun g : ℝ => (g,θ)) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hs₀ := (C.initial 1 (right_mem_Icc.mpr zero_le_one)).self_of_nhds.2.2.2.2.1
  have hz₀ := (C.initial 0 (left_mem_Icc.mpr zero_le_one)).self_of_nhds.2.2.1
  constructor
  · refine analytic_error ?_ ?_ C.left_shift
    · simp only [budget, middle, sub_self, zero_mul, zero_add]
      exact contDiffAt_const.mul ((hs.comp 0 (hv 1)).add (contDiffAt_id.mul (ht.comp 0 (hv 1))))
    · simp [budget, middle, hs₀, inv_mul_eq_div]
  · refine analytic_error ?_ ?_ C.right_shift
    · simp only [budget, middle, sub_zero, one_mul, zero_div, zero_mul, add_zero]
      exact hz.comp 0 (f := fun g : ℝ => (g,0)) (hv 0)
    · simp [budget, middle, hz₀]

theorem exists_curve_expansions :
    ∃ α h z r s t, Curve α h z r s t ∧
      ((fun g => budget z s t g 1 - (exp 1/2 + exp 1 * log (exp 1-1) * g)) =O[𝓝[>] 0]
        fun g => g^2) ∧
      ((fun g => budget z s t g 0 - (exp 1 + exp 1 * ((exp 1-1) * log (exp 1-1) - 2) * g))
        =O[𝓝[>] 0] fun g => g^2) := by
  obtain ⟨α,h,z,r,s,t,C,hc⟩ := exists_curve_analytic
  obtain ⟨_,_,hz,_,_,_⟩ := (hc 0 (left_mem_Icc.mpr zero_le_one)).self_of_nhds
  obtain ⟨_,_,_,_,hs,ht⟩ := (hc 1 (right_mem_Icc.mpr zero_le_one)).self_of_nhds
  exact ⟨α,h,z,r,s,t,C,C.expansions hz hs ht⟩

end Endpoints

end Six
