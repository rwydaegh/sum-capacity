import Letters.PilotRates
import Letters.PilotDelivery
import Letters.PilotSmooth
import Letters.PilotCode
import Letters.PilotParts

/-! One length for all Gaussian interference channels, with a prescribed
loss per user. The representative is chosen before the power correction. -/

noncomputable section
namespace Letters.Pilot
open Channel Operational Real
variable {n d : ℕ} {t ε P Q : ℝ}

theorem raw_error (x y : Parts n) (hn : 0 < n) (ht : 0 ≤ t) (a b c d l : ℝ) :
    (Approximation.first (rows a b (x.raw c l) (y.raw d (a*d)))).Erodes
      ((tests c (a*d) l (a*d)).eval (profile t x y)) (log (1+t)) := by
  have hb (u v : Bool) : row a (x.raw c l) (y.raw d (a*d)) u v ≤
      (test c (a*d) l (a*d) u v).eval (profile t x y) + log (1+t) := by
    rw [raw_row]
    exact initial_test x y (controlled x y hn) ht c (a*d) l u v
  exact ⟨hb true true,hb false true,hb true false,hb false false⟩

theorem corrected {v w : Tuple t} (a b : ℝ) {R₁ R₂ r₁ r₂ K₁ K₂ : ℝ}
    (ht : 0 ≤ t) (hε : 10*t ≤ ε) (hd : 0 < d) (hdiv : w.n ∣ d) (hm : Matched v w)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hx : v.x.p + τ (b*√P)^2 * v.x.q ≤ 1) (hy : v.y.p + τ (a*√Q)^2 * v.y.q ≤ 1)
    (h₁ : Uniform.Original (tests (√P) (a*√Q) (b*√P) (a*√Q))
      (profile t v.x v.y) R₁ r₁ K₁ K₂ t)
    (h₂ : Uniform.Original (tests (√Q) (b*√P) (a*√Q) (b*√P))
      (profile t v.y v.x) R₂ r₂ K₂ K₁ t) :
    (max (R₁-ε) 0, max (R₂-ε) 0) ∈ oneLetter a b P Q d := by
  obtain ⟨hX,hY⟩ := hm.power_bound ht hx hy
  let X := w.x.smooth (reduce t (√P)) (b*√P) t
  let Y := w.y.smooth (reduce t (√Q)) (a*√Q) t
  refine use_match ht hε hd hdiv hm h₁ h₂ a b X Y ?_ ?_ ?_ ?_
  · unfold X
    rw [smooth_power _ _ _ _ w.hn ht]
    exact reduced_power ht hP hX
  · unfold Y
    rw [smooth_power _ _ _ _ w.hn ht]
    exact reduced_power ht hQ hY
  · exact after_scaling w.x w.y w.hn ht a b (√P) (√Q) (b*√P) (a*√Q) X Y
      (fun u v => smooth_row _ _ _ _ _ _ _ _ u v w.hn ht)
  · exact after_scaling w.y w.x w.hn ht b a (√Q) (√P) (a*√Q) (b*√P) Y X
      (fun u v => smooth_row _ _ _ _ _ _ _ _ u v w.hn ht)


theorem from_code (u v : User n) (a b : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : u.energy P) (hv : v.energy Q) (ht : 0 < t) (hn : 0 < n) {R : ℝ}
    (hr : R - t ≤ u.rate) (hf : 2 * u.rate ≤ 2 * (u.messageInfo v a / (n : ℝ)) + t) :
    Uniform.Original (tests (√P) (a*√Q) (b*√P) (a*√Q))
      (profile t (parts u P b t) (parts v Q a t)) R (2*u.rate) (K u b t) (K v a t) t := by
  obtain ⟨I,e,hI,he⟩ := raw_rates u v a b hP hQ hu hv ht hn hf
  exact ⟨by linarith only [hr], _, I, e, hI, he,
    raw_error _ _ hn ht.le a b (√P) (√Q) (b*√P)⟩

/-- Theorem 10. The common length depends only on the allowed loss per
user. Both real cross gains, both power constraints and the rate pair
are quantified after the length. -/
theorem uniform (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ a b P Q : ℝ, 0 ≤ P → 0 ≤ Q →
      ∀ z ∈ region a b P Q, (max (z.1-ε) 0, max (z.2-ε) 0) ∈ oneLetter a b P Q d := by
  let t := min (1/4) (ε/10)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε' : 10*t ≤ ε := by linarith only [show t ≤ ε/10 from min_le_right _ _]
  obtain ⟨d,hd,hrep⟩ := representatives ht ht'
  refine ⟨d,hd,?_⟩
  intro a b P Q hP hQ z hz
  obtain ⟨n,hn,u,v,hu,hv,hr,hr',hf,hf'⟩ := exists_code hz ht
  let c : Tuple t := ⟨n,hn,parts u P b t,parts v Q a t,parts_bounded u hP hu b ht hn,
    parts_bounded v hQ hv a ht hn⟩
  obtain ⟨w,hw,hm⟩ := hrep c
  exact corrected a b ht.le hε' hd hw hm hP hQ (parts_power u hP hu b t hn)
    (parts_power v hQ hv a t hn) (from_code u v a b hP hQ hu hv ht hn hr hf)
    (from_code v u b a hQ hP hv hu ht hn hr' hf')

end Letters.Pilot
