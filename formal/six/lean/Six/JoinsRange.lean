import Six.JoinsLow
import Six.MiddleEdge
import Six.RightEdge

/-! The three scalar comparisons use one schedule at one gain. The two
bounds on the time-division interval apply at both closed endpoints.
Above the upper contact the comparison extends a fixed distance past e. -/

noncomputable section

namespace Six.Joins

open Real Set Letters.Operational

variable {g δ ε a b P : ℝ} {D : Plan g}

structure Window (δ ε : ℝ) (D : Plan g)  : Prop extends Lower δ D where
  start : D.mPlus ≤ exp 1+ε
  stop : exp 1+ε ≤ D.mStar
  middle : ∀ θ ∈ Icc (0:ℝ) 1,
    Near δ g (D.α (g,θ)) (D.h (g,θ)) (D.z (g,θ)) (D.r (g,θ)) (D.s (g,θ)) (D.t (g,θ)) ∧
    -√g/2 ≤ WA g (D.α (g,θ)) (D.h (g,θ)) (D.z (g,θ)) (D.r (g,θ))
  right : ∀ m ∈ Icc D.mPlus (exp 1+ε), ∃ s₁ t₁,
    Near δ g (rightA g m) (rightH g m) m (rightR g m) s₁ t₁ ∧
    WS g (rightA g m) (rightH g m) s₁ t₁ ≤ rightWA g m ∧ -√g/2 ≤ rightWA g m

theorem Lower.upper (C : Lower δ D) (H : Comparison δ g) (ha : a^2 = g) (hb : b^2 = g)
    (hP : 0 ≤ P) (hm : g^2*P ≤ D.mMinus) :
    sumCapacity a b P P ≤ D.rate (g^2*P) := by
  have he : g^2*P/g^2 = P := mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')
  rcases le_total (g^2*P) D.mL with hL | hL
  · rw [D.rate_noise hL, he]
    exact (C.private_capacity H ha hb hP hL).le
  rcases le_total (g^2*P) D.mS with hS | hS
  · rw [D.rate_affine hL hS]
    exact (C.affine_support H ha hb).upper ha hb D.pos D.low.slope_pos.le hP
  rw [D.rate_division hS hm, he]
  let v := 2*(g^2*P)
  have hv : v ∈ Icc D.s₀ (2*D.mMinus) :=
    ⟨by unfold v; unfold Plan.mS at hS; linarith, by unfold v; linarith⟩
  have hg := D.pos
  have hv' : 0 < v := D.low.single_pos.trans_le hv.1
  have h := StartRates.division_price hg hv'.le (1/(v+g^2))
  rw [show v/(2*g^2) = P by unfold v; field_simp, show v/2 = g^2*P by unfold v; ring] at h
  rw [h]
  exact (C.division_support H ha hb hv).upper ha hb hg (by positivity) hP

theorem Window.middle_upper (C : Window δ ε D) (H : Comparison δ g) (ha : a^2 = g)
    (hb : b^2 = g) (hP : 0 ≤ P) (hm : g^2*P ∈ Icc D.mMinus D.mPlus) :
    sumCapacity a b P P ≤ D.rate (g^2*P) := by
  obtain ⟨hv,he⟩ := D.θ_spec hm
  obtain ⟨hn,hw⟩ := C.middle _ hv
  have ht := D.adm.tie _ hv
  have hs := shared_support H C.radius ha hb D.pos C.small hn ht.price.ge hw
  have hm' := ht.mixedRate_eq
  unfold budget at he
  rw [he] at hm'
  rw [D.rate_fourth hm.1 hm.2, Plan.fourth, hm']
  exact hs.upper ha hb D.pos ((by norm_num : (0:ℝ) ≤ 1/4).trans
    (slope_range C.radius hn).1) hP

theorem upper_price {m : ℝ} (hg : 0 < g) (hr : 0 ≤ rightR g m) :
    fifth g (m/g^2) = -log g + rightA g m*m + rightWA g m/2 := by
  have he : rightR g m = m-1+g := rfl
  have hj : JA g m (rightR g m) = 0 := by
    obtain ⟨ha,hb⟩ := right_factors he
    have hk : 0 < K g m := hb ▸ (by positivity : 0 < 1+(1+g)*rightR g m)
    rw [JA, ha, hb, ← sq, div_self (pow_ne_zero _ hk.ne'), log_one, mul_zero]
  rw [← mixedRate_right hg hr he 0 0, rightWA, WA, hj, mixedRate]
  ring

theorem Window.right_upper (C : Window δ ε D) (H : Comparison δ g) (ha : a^2 = g)
    (hb : b^2 = g) (hP : 0 ≤ P) (hm : g^2*P ∈ Icc D.mPlus (exp 1+ε)) :
    sumCapacity a b P P ≤ D.rate (g^2*P) := by
  obtain ⟨s,t,hn,hs,hw⟩ := C.right _ hm
  have h := shared_support H C.radius ha hb D.pos C.small hn hs hw
  rw [D.rate_fifth hm.1 (hm.2.trans C.stop), upper_price D.pos
    ((by norm_num : (0:ℝ) ≤ 1/4).trans hn.r_lo)]
  exact h.upper ha hb D.pos ((by norm_num : (0:ℝ) ≤ 1/4).trans
    (slope_range C.radius hn).1) hP

theorem Window.capacity (C : Window δ ε D) (H : Comparison δ g) (ha : a^2 = g)
    (hb : b^2 = g) (hP : 0 ≤ P) (hm : g^2*P ≤ exp 1+ε) :
    sumCapacity a b P P = D.rate (g^2*P) := by
  refine le_antisymm ?_ (D.le_sumCapacity ha hb hP)
  rcases le_total (g^2*P) D.mMinus with h₁ | h₁
  · exact C.toLower.upper H ha hb hP h₁
  rcases le_total (g^2*P) D.mPlus with h₂ | h₂
  · exact C.middle_upper H ha hb hP ⟨h₁,h₂⟩
  exact C.right_upper H ha hb hP ⟨h₂,hm⟩

end Six.Joins

