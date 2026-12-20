import Six.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Entropy along the amplitude path. The squared relative score controls
the short part of the path. On the remaining interval we apply the mean
value theorem to a quadratically weighted difference of entropies. -/

noncomputable section

namespace Six.EulerPath

open Set

def beta (c u : ℝ) := 1 - c * (1-u)

def T (B A c u : ℝ) := B * beta c u - (B-A) * (beta c u)^2

def speed (B A c u : ℝ) := c * (2 * (B-A) * beta c u - B)

variable {ι : Type*} [Fintype ι]

/-- Differential and coupling data for the corrected entropy `f` and its
Gaussian replacement `fstar`. Here `J` is the residual relative Fisher
information, `D` its divergence, and `R` the Gaussian score square including
the factor `c * B`. In the tangent estimate `q` is squared displacement
divided by residual variance, and `d` is the score-displacement pairing. -/
structure Data (B A c : ι → ℝ) (g η E E' : ℝ) (f fstar : ℝ → ℝ) where
  F : ℝ → ℝ
  D : ℝ → ℝ
  J : ℝ → ι → ℝ
  R : ℝ → ι → ℝ
  nonneg : ∀ u ∈ Icc (1-2*η) 1, ∀ j, 0 ≤ J u j
  projection : ∀ j, MonotoneOn (fun u => T (B j) (A j) (c j) u ^ 2 * J u j) (Icc (1-2*η) 1)
  flow : ∀ u ∈ Icc (1-2*η) 1, HasDerivAt f (F u) u
  square : ∀ u ∈ Icc (1-2*η) 1, F u ≤
    ∑ j, c j * (T (B j) (A j) (c j) u ^ 2 * J u j) / (B j * beta (c j) u ^ 2)
  drop : ∀ u ∈ Icc (1-g) 1,
    HasDerivAt D (∑ j, speed (B j) (A j) (c j) u * J u j) u
  initial : D 1 ≤ E
  lower : 0 ≤ D (1-g)
  star : ∀ u ∈ Icc (1-2*η) (1-η), HasDerivAt fstar (-(∑ j, R u j)) u
  star_nonneg : ∀ u ∈ Icc (1-2*η) (1-η), ∀ j, 0 ≤ R u j
  tangent : ∀ u ∈ Icc (1-2*η) (1-η), ∃ d q : ι → ℝ,
    (∀ j, 0 ≤ q j ∧ c j * B j * d j ^ 2 ≤ R u j * T (B j) (A j) (c j) u * q j) ∧
    (∑ j, q j) ≤ E' ∧ f u ≤ fstar u + ∑ j, (2*d j + q j)

/-- One block with amplitude equal to the path parameter. -/
abbrev Single (B g η E E' : ℝ) (f fstar : ℝ → ℝ) :=
  Data (fun _ : Unit => B) (fun _ => g*B) (fun _ => 1) g η E E' f fstar

variable {B A c : ι → ℝ} {K g η E E' : ℝ} {f fstar : ℝ → ℝ}

section Scalar

variable {b a k u r : ℝ}

/-- The noise variance decreases at rate `speed` as the amplitude
increases. -/
theorem T_deriv (b a k u : ℝ) : HasDerivAt (T b a k) (-speed b a k u) u := by
  have hd : HasDerivAt (beta k) k u := by
    convert (((hasDerivAt_id' u).const_sub 1).const_mul k).const_sub 1 using 1
    · rfl
    ring
  unfold T speed
  convert (hd.const_mul b).sub ((hd.pow 2).const_mul (b-a)) using 1
  ring

theorem beta_bounds (hk : 1/2 ≤ k) (hk' : k ≤ 2) (hη' : η ≤ 1/32)
    (hu : u ∈ Icc (1-2*η) 1) : 7/8 ≤ beta k u ∧ beta k u ≤ 1 := by
  have hn := sub_nonneg.mpr hu.2
  unfold beta
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hk' hn, hu.1, hη']
  · exact sub_le_self _ (mul_nonneg (by linarith only [hk]) hn)

theorem speed_lower (hb : 0 < b) (ha : a ≤ b/8) (hk : 1/2 ≤ k)
    (hu : 7/8 ≤ beta k u) : b/4 ≤ speed b a k u := by
  have h : b/2 ≤ 2*(b-a)*beta k u - b := by
    linarith only [hb, ha, mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ b-a)]
  unfold speed
  exact le_trans (by linarith : b/4 ≤ 1/2 * (b/2))
    (mul_le_mul hk h (by positivity) (by linarith))

theorem T_bounds (hb : 0 < b) (ha : 0 ≤ a) (hu : 0 ≤ beta k u)
    (hu' : beta k u ≤ 1) (hr : 1 - beta k u ≤ r) :
    0 ≤ T b a k u ∧ T b a k u ≤ b*r + a := by
  have h : T b a k u = b*(1 - beta k u)*beta k u + a*beta k u^2 := by
    unfold T
    ring
  have hn := sub_nonneg.mpr hu'
  rw [h]
  exact ⟨by positivity, add_le_add
    ((mul_le_of_le_one_right (by positivity) hu').trans (mul_le_mul_of_nonneg_left hr hb.le))
    (mul_le_of_le_one_right ha (pow_le_one₀ hu hu'))⟩

private theorem score_upper (hb : 0 < b) (hk : k ≤ 2)
    (hu : 7/8 ≤ beta k u) (hr : 0 ≤ r) :
    k*r / (b*beta k u^2) ≤ 8*(r/b) := by
  have he : k ≤ 8 * beta k u^2 := by nlinarith
  have hp : 0 < beta k u := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he hr]

private theorem cost_upper (hb : 0 < b) (hr : 0 ≤ r) (ht : 0 ≤ T b a k u)
    (ht' : T b a k u ≤ b*((K+2)*g)) (hs : b/4 ≤ speed b a k u) :
    T b a k u ^ 2 * r / b ≤ 4*(K+2)^2*g^2 * (speed b a k u * r) := by
  rw [div_le_iff₀ hb]
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht ht' 2) hr
  have h₂ := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 4*(K+2)^2*g^2*r*b)
  linarith only [h₁, h₂]

end Scalar

private theorem increment {a b C : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ u ∈ Icc a b, HasDerivAt f (F u) u) (h : ∀ u ∈ Icc a b, F u ≤ C) :
    f b - f a ≤ C * (b-a) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    ?_ a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  intro u hu
  rw [(hd u (interior_subset hu)).deriv]
  exact h u (interior_subset hu)

private theorem short_of_slope {F W D d : ℝ → ℝ} {L : ℝ}
    (hg : 0 < g) (hη : g ≤ η) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hd : ∀ u ∈ Icc (1-2*η) 1, HasDerivAt f (F u) u)
    (hF : ∀ u ∈ Icc (1-2*η) 1, F u ≤ 8*W u)
    (hW : MonotoneOn W (Icc (1-2*η) 1))
    (hD : ∀ u ∈ Icc (1-g) 1, HasDerivAt D (d u) u)
    (hcost : ∀ u ∈ Icc (1-g) 1, W u ≤ L*g^2*d u)
    (h1 : D 1 ≤ E) (h0 : 0 ≤ D (1-g)) :
    ∀ u ∈ Icc (1-2*η) (1-η), f 1 ≤ f u + 16*L*((g+η)*g*E) := by
  have ha : 1 - g ≤ 1 := by linarith
  have ha' : 1 - g ∈ Icc (1-2*η) 1 := ⟨by linarith, ha⟩
  have sub : Icc (1-g) 1 ⊆ Icc (1-2*η) 1 := Icc_subset_Icc ha'.1 le_rfl
  have hdrop := mul_le_mul_of_nonneg_left (show D 1 - D (1-g) ≤ E by linarith)
    (by positivity : 0 ≤ L*g^2)
  have he : f 1 - f (1-g) ≤ 8*(L*g^2*E) := by
    have H := increment (f := fun t => f t - 8*(L*g^2)*D t) (C := 0)
      (F := fun t => F t - 8*(L*g^2)*d t) ha
      (fun t ht => (hd t (sub ht)).sub ((hD t ht).const_mul _))
      (fun t ht => by linarith only [hF t (sub ht), hcost t ht])
    linarith only [H, hdrop]
  have hw : W (1-g) ≤ L*g*E := by
    have H := increment (f := fun t => -(L*g^2)*D t) (C := -W (1-g))
      (F := fun t => -(L*g^2)*d t) ha (fun t ht => (hD t ht).const_mul _)
      (fun t ht => by linarith only [(hW ha' (sub ht) ht.1).trans (hcost t ht)])
    apply le_of_mul_le_mul_left _ hg
    linarith only [H, hdrop]
  intro u hu
  have hut : u ≤ 1-g := by linarith only [hu.2,hη]
  have sub' : Icc u (1-g) ⊆ Icc (1-2*η) 1 := Icc_subset_Icc hu.1 ha
  have hf := increment (C := 8*(L*g*E)) (F := F) hut
    (fun t ht => hd t (sub' ht))
    (fun t ht => by linarith only [hF t (sub' ht), (hW (sub' ht) ha' ht.2).trans hw])
  have hl := mul_le_mul_of_nonneg_left (show 1-g-u ≤ 2*η by linarith only [hu.1,hg])
    (by positivity : 0 ≤ 8*(L*g*E))
  linarith only [he, hf, hl, show 0 ≤ L*g^2*E by positivity]

/-- The factor 4 comes from differentiating the quadratic weight and
the doubled entropy units. Keeping the time factor on the pairing
avoids any division by the distance to the endpoint. -/
private theorem young {t d q R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) (hq : 0 ≤ q)
    (hd : d^2 ≤ H*q*R) : 4*t*d ≤ t^2*R + 4*H*q := by
  rcases hR.eq_or_lt with hz | hp
  · rw [← hz, mul_zero] at hd
    have : d = 0 := by nlinarith
    rw [this, mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [hd, sq_nonneg (t*R-2*d)]

/-- At each comparison time `u`, the negative derivative of `fstar`
absorbs the transport pairing. A single mean value bound on the weighted
difference replaces both integration and averaging over `u`. -/
theorem weighted {C X : ℝ} {R : ℝ → ℝ} (hη : 0 < η)
    (hd : ∀ u ∈ Icc (1-2*η) (1-η), HasDerivAt fstar (-(R u)) u)
    (h : ∀ u ∈ Icc (1-2*η) (1-η),
      2*(1-η-u)*(X-fstar u) ≤ (1-η-u)^2*R u + C*η) :
    X ≤ fstar (1-2*η) + C := by
  let G := fun u => (1-η-u)^2 * (fstar u - X)
  let d := fun u => 2*(1-η-u)*(X-fstar u) - (1-η-u)^2*R u
  have hdG : ∀ u ∈ Icc (1-2*η) (1-η), HasDerivAt G (d u) u := by
    intro u hu
    unfold G d
    convert ((((hasDerivAt_id' u).const_sub (1-η)).pow 2).mul
      ((hd u hu).sub_const X)) using 1
    simp only [Pi.pow_apply]
    ring
  have he := increment (C := C*η) (by linarith : 1-2*η ≤ 1-η) hdG
    (fun u hu => sub_le_iff_le_add'.mpr (h u hu))
  unfold G at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hη)
  linarith only [he]

private theorem small_T {b a k u r : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (ha' : a ≤ K*g*b) (hk : k ≤ 2) (hu : 7/8 ≤ beta k u) (hu' : beta k u ≤ 1)
    (htu : u ≤ 1) (hr : 1-u ≤ r) :
    0 ≤ T b a k u ∧ T b a k u ≤ b*(K*g+2*r) := by
  have he : 1-beta k u ≤ 2*r := by
    unfold beta
    linarith only [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr htu), hr]
  obtain ⟨hl,hh⟩ := T_bounds hb ha (by linarith only [hu] : 0 ≤ beta k u) hu' he
  exact ⟨hl, by linarith only [hh, ha']⟩

theorem short (hB : ∀ j, 0 < B j) (hA : ∀ j, 0 ≤ A j) (hA' : ∀ j, A j ≤ K*g*B j)
    (hc : ∀ j, 1/2 ≤ c j) (hc' : ∀ j, c j ≤ 2)
    (hg : 0 < g) (hη : g ≤ η) (hη' : η ≤ 1/32) (hk : K*g ≤ 1/8)
    (hE : 0 ≤ E) (h : Data B A c g η E E' f fstar) :
    ∀ u ∈ Icc (1-2*η) (1-η), f 1 ≤ f u + 16*(4*(K+2)^2)*((g+η)*g*E) := by
  let W := fun u => ∑ j, T (B j) (A j) (c j) u ^ 2 * h.J u j / B j
  refine short_of_slope (W := W) hg hη hE (by positivity) h.flow ?_ ?_ h.drop ?_ h.initial h.lower
  · intro u hu
    apply (h.square u hu).trans
    unfold W
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => score_upper (hB j) (hc' j)
      (beta_bounds (hc j) (hc' j) hη' hu).1 (mul_nonneg (sq_nonneg _) (h.nonneg u hu j))
  · intro u hu t ht hut
    exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
      (h.projection j hu ht hut) (hB j).le
  · intro u hu
    have hu' : u ∈ Icc (1-2*η) 1 := ⟨by linarith only [hu.1,hg,hη], hu.2⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hb, hb'⟩ := beta_bounds (hc j) (hc' j) hη' hu'
    have hsmall : A j ≤ B j / 8 := by
      linarith only [hA' j, mul_le_mul_of_nonneg_right hk (hB j).le]
    obtain ⟨ht, ht'⟩ := small_T (hB j) (hA j) (hA' j) (hc' j) hb hb' hu.2
      (by linarith only [hu.1] : 1-u ≤ g)
    rw [show K*g+2*g = (K+2)*g by ring] at ht'
    exact cost_upper (hB j) (h.nonneg u hu' j) ht ht' (speed_lower (hB j) hsmall (hc j) hb)


section Completion

/-- Completion of the square in the entropy derivative. The three
capitalized powers are second moments, and SQ is the output score
paired with the interfering signal. -/
theorem square_eq {F2 S2 Q2 SQ J A B T T' u n eZ eQ : ℝ}
    (hB : 0 < B) (hu : 0 < u) (ht : 0 < T)
    (hF : F2 = J+n/T-eZ/T^2) (hQ : Q2 = eQ + n*(B-A))
    (hT : T = B*u-(B-A)*u^2) (hd : T' = 2*T/u-B) :
    T'*S2+2*SQ - (n/u-eZ/(B*u^2)+eQ/B) =
      T^2*J/(B*u^2) - B*(S2 - 2*(T/(B*u))*S2 - 2/B*SQ + (T/(B*u))^2*F2 + Q2/B^2) := by
  rw [hF, hQ, hd]
  field_simp
  rw [hT]
  ring

theorem square_le {F2 S2 Q2 SQ J A B T T' u n eZ eQ : ℝ}
    (hB : 0 < B) (hu : 0 < u) (ht : 0 < T)
    (hsq : 0 ≤ S2 - 2*(T/(B*u))*S2 - 2/B*SQ + (T/(B*u))^2*F2 + Q2/B^2)
    (hF : F2 = J+n/T-eZ/T^2) (hQ : Q2 = eQ + n*(B-A))
    (hT : T = B*u-(B-A)*u^2) (hd : T' = 2*T/u-B) :
    T'*S2+2*SQ - (n/u-eZ/(B*u^2)+eQ/B) ≤ T^2*J/(B*u^2) := by
  rw [square_eq hB hu ht hF hQ hT hd]
  exact sub_le_self _ (mul_nonneg hB.le hsq)

theorem square_star {F2 S2 Q2 SQ A B T T' u n eQ R : ℝ}
    (hB : 0 < B) (hu : 0 < u) (ht : 0 < T)
    (hsq : R = B*(S2 - 2*(T/(B*u))*S2 - 2/B*SQ + (T/(B*u))^2*F2 + Q2/B^2))
    (hF : F2 = n/T) (hQ : Q2 = eQ + n*(B-A))
    (hT : T = B*u-(B-A)*u^2) (hd : T' = 2*T/u-B) :
    T'*S2+2*SQ - (n/u+eQ/B) = -R := by
  have he := square_eq (J := 0) (eZ := 0) (S2 := S2) (SQ := SQ) (F2 := F2) hB hu ht
    (by simpa using hF) hQ hT hd
  rw [hsq]
  simpa only [zero_div, sub_zero, mul_zero, zero_sub] using he

end Completion

private theorem pairing {b a k u q R d : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (ha' : a ≤ K*g*b) (hk : 1/2 ≤ k) (hk' : k ≤ 2) (hK : 0 ≤ K)
    (hg : 0 < g) (hη : g ≤ η) (hη' : η ≤ 1/32) (hu : u ∈ Icc (1-2*η) (1-η))
    (hR : 0 ≤ R) (hq : 0 ≤ q) (hd : k*b*d^2 ≤ R*T b a k u*q) :
    2*(1-η-u)*(2*d+q) ≤ (1-η-u)^2*R + ((8*(K+4)+2)*η)*q := by
  have hh := hg.trans_le hη
  have hu' : u ≤ 1 := by linarith only [hu.2,hh]
  obtain ⟨hl, hh'⟩ := beta_bounds hk hk' hη' (show u ∈ Icc (1-2*η) 1 from ⟨hu.1,hu'⟩)
  have ht := (small_T hb ha ha' hk' hl hh' hu' (by linarith only [hu.1] : 1-u ≤ 2*η)).2
  have hl' : T b a k u ≤ b*((K+4)*η) := by
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hb.le)
    linarith only [mul_le_mul_of_nonneg_left hη hK]
  have hsq : d^2 ≤ (2*(K+4)*η)*q*R := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hd, mul_le_mul_of_nonneg_right hl' (mul_nonneg hR hq),
      mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ b*d^2)]
  have he := young (t := 1-η-u) hR (by positivity) hq hsq
  linarith only [he, mul_le_mul_of_nonneg_right hu.1 hq]

private theorem compare {X : ℝ} (hB : ∀ j, 0 < B j) (hA : ∀ j, 0 ≤ A j)
    (hA' : ∀ j, A j ≤ K*g*B j) (hc : ∀ j, 1/2 ≤ c j) (hc' : ∀ j, c j ≤ 2)
    (hK : 0 ≤ K) (hg : 0 < g) (hη : g ≤ η) (hη' : η ≤ 1/32)
    (h : Data B A c g η E E' f fstar) (hx : ∀ u ∈ Icc (1-2*η) (1-η), X ≤ f u) :
    X ≤ fstar (1-2*η) + (8*(K+4)+2)*E' := by
  have hh := hg.trans_le hη
  refine weighted hh h.star ?_
  intro u hu
  obtain ⟨d,q,hd,hq,hf⟩ := h.tangent u hu
  have he : 2*(1-η-u)*(∑ j, (2*d j+q j)) ≤
      (1-η-u)^2*(∑ j, h.R u j) + ((8*(K+4)+2)*η)*(∑ j, q j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => pairing (hB j) (hA j) (hA' j) (hc j) (hc' j) hK
      hg hη hη' hu (h.star_nonneg u hu j) (hd j).1 (hd j).2
  have ht := mul_le_mul_of_nonneg_left
    (show X - fstar u ≤ ∑ j, (2*d j + q j) by linarith only [hx u hu, hf])
    (mul_nonneg zero_le_two (sub_nonneg.mpr hu.2))
  have hl := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (8*(K+4)+2)*η)
  linarith only [ht, he, hl]

/-- Block amplitude estimate with an explicit constant. Only the ratio
of the residual reference to the full reference needs an upper bound. -/
theorem path (hB : ∀ j, 0 < B j) (hA : ∀ j, 0 ≤ A j) (hA' : ∀ j, A j ≤ K*g*B j)
    (hc : ∀ j, 1/2 ≤ c j) (hc' : ∀ j, c j ≤ 2) (hK : 0 ≤ K)
    (hg : 0 < g) (hη : g ≤ η) (hη' : η ≤ 1/32) (hk : K*g ≤ 1/8)
    (hE : 0 ≤ E) (hE' : 0 ≤ E') (h : Data B A c g η E E' f fstar) :
    f 1 ≤ fstar (1-2*η) + 64*(K+2)^2*((g+η)*g*E + E') := by
  have hs := short hB hA hA' hc hc' hg hη hη' hk hE h
  have hd := compare (X := f 1 - 16*(4*(K+2)^2)*((g+η)*g*E)) hB hA hA' hc hc' hK
    hg hη hη' h fun u hu => sub_le_iff_le_add.mpr (hs u hu)
  have he : 8*(K+4)+2 ≤ 64*(K+2)^2 := by nlinarith
  linarith only [hd, mul_le_mul_of_nonneg_right he hE']

/-- In the single-block regime above Euler's number the residual
reference is exactly `g*B`. No upper or lower cutoff on `B > 0` is needed. -/
theorem single {B : ℝ} (hB : 0 < B) (hg : 0 < g) (hη : g ≤ η) (hη' : η ≤ 1/32)
    (hE : 0 ≤ E) (hE' : 0 ≤ E') (h : Single B g η E E' f fstar) :
    f 1 ≤ fstar (1-2*η) + 576*((g+η)*g*E + E') := by
  have he := path (K := 1) (fun _ => hB) (fun _ => mul_nonneg hg.le hB.le)
    (fun _ => by simp) (fun _ => by norm_num) (fun _ => by norm_num)
    zero_le_one hg hη hη' (by linarith only [hη, hη']) hE hE' h
  norm_num at he
  exact he

end Six.EulerPath
