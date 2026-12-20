import Six.Near

/-! Payment of the two displacement costs in the phase comparison.
The low block uses the direct information gain. On the weak block the
two transport estimates feed back into one another with coefficient K g².
All quantities in the inequalities below are sums over both senders. -/

noncomputable section
namespace Six.Payment
open Real

variable {g p lam ε θ K CL EL TD R Q B : ℝ}

/-- Add both low transport estimates before applying the common slope. -/
theorem sum_low {EL₁ EL₂ TD₁ TD₂ R₁ R₂ : ℝ}
    (h₁ : EL₁ ≤ g*CL*(TD₁+K*(R₁+Q+g*θ*B)))
    (h₂ : EL₂ ≤ g*CL*(TD₂+K*(R₂+Q+g*θ*B))) :
    EL₁+EL₂ ≤ g*CL*((TD₁+TD₂)+K*((R₁+R₂)+2*(Q+g*θ*B))) := by
  linarith

/-- The transport cost on the common low coordinates. -/
theorem payL (hg : 0 ≤ g) (hp : 0 < p) (hl : 0 ≤ lam) (hK : 0 ≤ K) (hCL : 0 ≤ CL)
    (hθ : θ ≤ 1) (hTD : 0 ≤ TD) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hscale : g*CL ≤ 3*√g) (hcoef : lam*(g*CL)*p ≤ 1-3*ε)
    (hlow : EL ≤ g*CL*(TD+K*(R+2*(Q+g*θ*B)))) :
    lam*EL-(1-2*ε)/p*TD ≤ -(ε/p)*TD+6*lam*K*√g*(R+Q+g*B) := by
  have hr : R+2*(Q+g*θ*B) ≤ 2*(R+Q+g*B) := by
    linarith [mul_le_mul_of_nonneg_left hθ (mul_nonneg hg hB)]
  have he : lam*(g*CL)*K*(R+2*(Q+g*θ*B)) ≤ 6*lam*K*√g*(R+Q+g*B) := by
    calc
      _ ≤ lam*(g*CL)*K*(2*(R+Q+g*B)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = g*CL*(2*lam*K*(R+Q+g*B)) := by ring
      _ ≤ 3*√g*(2*lam*K*(R+Q+g*B)) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by ring
  have ht := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr hcoef) hTD
  rw [show (1-3*ε)/p = (1-2*ε)/p - ε/p by ring] at ht
  linarith [mul_le_mul_of_nonneg_left hlow hl]

variable {H h ζ ω T D G a : ℝ}

/-- In the weak transport bound each sender uses the other sender's
transport cost, divergence and score loss. -/
theorem sum_weak {T₁ T₂ D₁ D₂ G₁ G₂ : ℝ}
    (h₁ : T₁ ≤ (1+ζ)*H*D₁+K*(G₂+g*(Q+B+D₂)+g^2*T₂))
    (h₂ : T₂ ≤ (1+ζ)*H*D₂+K*(G₁+g*(Q+B+D₁)+g^2*T₁)) :
    T₁+T₂ ≤ (1+ζ)*H*(D₁+D₂)+K*((G₁+G₂)+g*(2*(Q+B)+(D₁+D₂))+g^2*(T₁+T₂)) := by
  linarith

/-- The cost of the weak Gaussian replacement is absorbed by the weighted
output divergence. The remainder is of order g. -/
theorem payB (hg : 0 ≤ g) (hg1 : g ≤ 1) (hl : 0 ≤ lam) (hK : 0 ≤ K)
    (ha : a = g*h) (hD : 0 ≤ D) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hsmall : K*g^2 ≤ 1/2) (hcoef : lam*((1+ζ)*H+K*g) ≤ (1-ω)*h*(1-K*g^2))
    (hweak : T ≤ (1+ζ)*H*D+K*(G+g*(2*(Q+B)+D)+g^2*T)) :
    lam*g*T ≤ (1-ω)*a*D + 4*lam*K*g*(G+Q+g*B) := by
  rw [ha]
  have hw : (1-K*g^2)*T ≤ ((1+ζ)*H+K*g)*D + 2*K*(G+Q+g*B) := by
    have hr : G+g*(2*(Q+B)) ≤ 2*(G+Q+g*B) := by
      linarith [mul_le_mul_of_nonneg_right hg1 hQ]
    linarith [mul_le_mul_of_nonneg_left hr hK]
  apply le_of_mul_le_mul_left _ (show 0 < 1-K*g^2 by linarith)
  have he := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ 4*lam*K*g*(G+Q+g*B) by positivity)
  have hc := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hg hD)
  have hm := mul_le_mul_of_nonneg_left hw (mul_nonneg hl hg)
  linarith only [he, hc, hm]

/-- At the private stationary point the low transport factor is O(√g).
Its product with p is bounded by the reciprocal slope. -/
theorem low_coefficients {α : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hp : 0 < p)
    (hα : 1/4 ≤ α) (he : 0 ≤ 1-3*ε) (hl : lam ≤ (1-3*ε)*α)
    (hstat : α*g*((1+g)*p+g)*(1+p) = 1) :
    g*(1+p) ≤ 3*√g ∧ lam*(g*(1+p))*p ≤ 1-3*ε := by
  have hα' : 0 < α := by linarith
  have hden : α*(g*(1+p))*p ≤ 1 := by
    have hk : p ≤ (1+g)*p+g := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ α*g*(1+p) by positivity)]
  constructor
  · have hs : g*p^2 ≤ 4 := by
      have hh := mul_le_mul_of_nonneg_right hα (show 0 ≤ g*(1+p)*p by positivity)
      linarith [mul_pos hg hp]
    have hsq := Real.sq_sqrt hg.le
    have hb : g*p ≤ 2*√g := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left hs hg.le]
    have hg' : g ≤ √g := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith
    linarith
  · calc
      _ ≤ (1-3*ε)*α*(g*(1+p))*p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity)) hp.le
      _ = (1-3*ε)*(α*(g*(1+p))*p) := by ring
      _ ≤ _ := mul_le_of_le_one_right he hden

/-- Stationarity of the common power gives a bound for H/h that does
not require the weak power to converge to a particular value. -/
theorem weak_slope {α₀ z r s t : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (hs : 1 ≤ s)
    (ht : 0 ≤ t) (hstat : Stationary g α₀ h z r s t) :
    (α₀-g)*(s+g+t) ≤ h := by
  have hz : 1 ≤ Zs g s t := by
    unfold Zs
    exact hs.trans (le_add_of_nonneg_right (by positivity))
  have hz' : 0 < Zs g s t := by linarith
  have hc : g*(1-g*h)/Zs g s t ≤ g := by
    apply (div_le_iff₀ hz').mpr
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg hg.le hh)).trans hz) hg.le
  have hH : 0 < s+g+t := by linarith
  exact (le_div_iff₀ hH).mp (by linarith [hstat.t_eq])

theorem weak_coefficients (hg : 0 < g) (hg1 : g ≤ 1) (hh : 1/2 ≤ h)
    (hK : 0 ≤ K) (hsm : K*g ≤ ε/4) (he : 0 < ε) (he1 : ε ≤ 1)
    (hl1 : lam ≤ 1) (hc : lam*H ≤ (1-3*ε)*h) :
    K*g^2 ≤ 1/2 ∧ lam*((1+ε)*H+K*g) ≤ (1-ε)*h*(1-K*g^2) := by
  have hh' : 0 ≤ h := by linarith
  have hs : K*g^2 ≤ ε/4 := by
    linarith [mul_le_mul_of_nonneg_left hg1 (mul_nonneg hK hg.le)]
  refine ⟨by linarith, ?_⟩
  have hmain : lam*(1+ε)*H ≤ (1-2*ε)*h := by
    linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+ε by positivity),
      mul_nonneg (sq_nonneg ε) hh']
  have he₁ : lam*(K*g) ≤ ε*h/2 := by
    linarith [mul_le_mul_of_nonneg_right hl1 (mul_nonneg hK hg.le),
      mul_le_mul_of_nonneg_left hh he.le]
  have he₂ : (1-ε)*h*(K*g^2) ≤ ε*h/2 := by
    linarith [mul_le_mul_of_nonneg_left hs hh',
      show 0 ≤ ε*h*(K*g^2) by positivity, mul_nonneg he.le hh']
  linarith only [hmain, he₁, he₂]

/-- Fix the transport constants before choosing the gain threshold.
The same ε can be used as the slack in the weak payment and as the
triangle-inequality parameter in the weak transport estimate. -/
theorem payments {KL KB : ℝ} (hl : 0 ≤ lam) (he : 0 < ε)
    (hgap : lam * exp 1 < 1 - 3*ε) (hlK : 0 ≤ KL) (hbK : 0 ≤ KB) :
    ∃ δ > 0, ∀ {g α₀ h z r s t α p : ℝ}, 0 < g → g < δ → Near δ g α₀ h z r s t →
      1/4 ≤ α → (exp 1)⁻¹ - δ ≤ α → 0 < p → α*g*((1+g)*p+g)*(1+p) = 1 →
      (∀ {EL TD R Q B θ : ℝ}, θ ≤ 1 → 0 ≤ TD → 0 ≤ R → 0 ≤ Q → 0 ≤ B →
        EL ≤ g*(1+p)*(TD+KL*(R+2*(Q+g*θ*B))) →
        lam*EL-(1-2*ε)/p*TD ≤ -(ε/p)*TD+6*lam*KL*√g*(R+Q+g*B)) ∧
      (∀ {T D G Q B a : ℝ}, a = g*h → 0 ≤ D → 0 ≤ G → 0 ≤ Q → 0 ≤ B →
        T ≤ (1+ε)*(s+g+t)*D+KB*(G+g*(2*(Q+B)+D)+g^2*T) →
        lam*g*T ≤ (1-ε)*a*D + 4*lam*KB*g*(G+Q+g*B)) := by
  have he₀ : 0 < 1-3*ε := lt_of_le_of_lt (by positivity) hgap
  have h₀ : lam/(1-3*ε) < (exp 1)⁻¹ := by
    rw [div_lt_iff₀ he₀, mul_comm, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos 1)]
    exact hgap
  let δ := min (1/2 : ℝ) (min (((exp 1)⁻¹ - lam/(1-3*ε))/2) (ε/(4*(KB+1))))
  have hδ : 0 < δ := by
    unfold δ
    have := sub_pos.mpr h₀
    positivity
  have hδ₁ : δ ≤ 1/2 := min_le_left _ _
  have hδ₂ : δ ≤ ((exp 1)⁻¹ - lam/(1-3*ε))/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ ε/(4*(KB+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro g α₀ h z r s t α p hg hgd hnear hα hα' hp hstat
  have hE : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have hg1 : g ≤ 1 := by linarith
  have hLam (b : ℝ) (hb : (exp 1)⁻¹ - 2*δ ≤ b) : lam ≤ (1-3*ε)*b := by
    rw [mul_comm, ← div_le_iff₀ he₀]
    linarith
  constructor
  · intro EL TD R Q B θ hθ hTD hR hQ hB hlow
    have hL := low_coefficients hg hg1 hp hα he₀.le (hLam α (by linarith)) hstat
    exact payL hg.le hp hl hlK (by positivity) hθ hTD hR hQ hB hL.1 hL.2 hlow
  · intro T D G Q B a ha hD hG hQ hB hweak
    have hh : 1/2 ≤ h := by linarith [hnear.h_lo]
    have hs : 1 ≤ s := by linarith [(abs_lt.mp hnear.s_close).1]
    have hl₀ := hLam (α₀-g) (by linarith [(abs_lt.mp hnear.slope).1])
    have hc : lam*(s+g+t) ≤ (1-3*ε)*h := by
      have hw := weak_slope hg (by linarith) hs hnear.t_lo hnear.stationary
      have hH : 0 ≤ s+g+t := by linarith [hnear.t_lo]
      linarith [mul_le_mul_of_nonneg_right hl₀ hH, mul_le_mul_of_nonneg_left hw he₀.le]
    have hsm : KB*g ≤ ε/4 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 4*(KB+1))).mp (hgd.le.trans hδ₃)]
    have hl1 : lam ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hE hl]
    have hW := weak_coefficients hg hg1 hh hbK hsm he (by linarith) hl1 hc
    exact payB hg.le hg1 hl hbK ha hD hG hQ hB hW.1 hW.2 hweak

end Six.Payment
