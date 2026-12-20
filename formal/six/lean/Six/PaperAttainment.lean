import Six.PaperFourth

/-! The same three-phase family contains a maximizing scheme in every range. -/

noncomputable section

namespace Six.PaperAttainment

open Letters GaussianRows PaperFourth StartRates EndRates

variable {a b g P R A B θ v : ℝ}

/-- The simultaneous private phase and the two turns use no common messages. -/
theorem mixture (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1-θ)*noise g A + θ*division B ∈ sums g ((1-θ)*A + θ*B) := by
  let y := Gaussian.schedule g θ A A (2*B) 0 (2*B) 0
  have hp : 0 ≤ 2*B := by positivity
  have hs := Gaussian.shares hθ hθ1
  have hy : y.Valid := Rows.blend_valid (valid hg hA hA le_rfl le_rfl)
    (valid hg hp le_rfl le_rfl le_rfl) (valid hg le_rfl hp le_rfl le_rfl)
    hs.rev hs.marked hs.base
  obtain ⟨ha,hb,hc,hd⟩ := Gaussian.schedule_symm g θ A A (2*B) 0 (2*B) 0
  have hj : y.S + y.T - 2*y.D = 0 := by
    unfold y
    rw [Gaussian.schedule_J, private_J, private_J, mul_zero, mul_zero, add_zero]
  have hD : y.D = (1-θ)*(2*noise g A) + θ*(2*division B) := by
    unfold y
    rw [Gaussian.schedule_D, private_D hg hA, single_D]
  refine ⟨θ,A,A,2*B,0,hθ,hθ1,hA,le_rfl,hp,le_rfl,le_of_eq (by ring),
    Gaussian.split y,Gaussian.split_allows hy ha hb hc hd hj.le (.inl hj),?_⟩
  change y.a₁ = y.a₂ at ha
  change y.d₁ = y.d₂ at hd
  rw [Rows.S, Rows.T] at hj
  simp only [Gaussian.split, Rates.sum]
  linarith only [ha,hd,hj,hD]

/-- At high power the two exchanged phases have zero duration. -/
theorem phase (hg : 0 < g) (hg1 : g < 1) (hv : 0 ≤ v) (hvm : v ≤ privatePower g P) :
    (rows g P P v v).S / 2 ∈ sums g P := by
  obtain ⟨hP,hlt⟩ := power_bounds hg hg1 (hv.trans hvm)
  have hvP := hvm.trans hlt.le
  have hj := phase_J_nonpos hg hP hv hvP hvm
  have hc : (rows g P P v v).c₁ ≤ (rows g P P v v).b₁ :=
    (sub_le_sub_iff_right (rows g P P v v).a₁).mp (Gaussian.common_bound hg.le hg1.le hv hvP hv P)
  refine ⟨0,P,v,0,0,le_rfl,zero_le_one,hv,hvP,le_rfl,le_rfl,by simp,
    Gaussian.split (rows g P P v v),?_,?_⟩
  · have he : Gaussian.schedule g 0 P v 0 0 0 0 = rows g P P v v := by
      simp [Gaussian.schedule, Rows.blend, Phases.mix]
    rw [he]
    exact Gaussian.split_allows (valid hg.le hv hv hvP hvP) rfl rfl rfl rfl hj (.inr hc)
  · simp only [Gaussian.split, Rates.sum, Rows.S, rows]
    ring

/-- At every power the plan's rate belongs to the family itself. -/
theorem mem (D : Plan g) (hP : 0 ≤ P) : D.rate (g^2*P) ∈ sums g P := by
  have he : g^2 * P / g^2 = P := mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')
  rcases le_total (g^2 * P) D.mL with hL | hL
  · rw [D.rate_noise hL, he]
    simpa using mixture D.pos.le hP hP (θ := 0) le_rfl zero_le_one
  rcases le_total (g^2 * P) D.mS with hS | hS
  · obtain ⟨θ,hθ,hθ1,hpow,hrate⟩ :=
      affine_schedule D.pos D.low.private_pos.le D.low.price hL hS
    rw [D.rate_affine hL hS, Plan.affine, ← hrate, ← hpow]
    exact mixture D.pos.le (div_nonneg D.low.private_pos.le D.pos.le)
      (div_nonneg D.low.single_pos.le (by positivity)) hθ hθ1
  rcases le_total (g^2 * P) D.mMinus with hn | hn
  · rw [D.rate_division hS hn, he]
    simpa using mixture D.pos.le hP hP (θ := 1) zero_le_one le_rfl
  rcases le_total (g^2 * P) D.mPlus with hp | hp
  · exact rate_mem D ⟨hn,hp⟩
  have hm : 5/2 ≤ g^2*P := D.high.trans hp
  have hv : 0 ≤ privatePower g P := by unfold privatePower; linarith [D.pos]
  have hpos := (power_bounds D.pos D.lt_one hv).1
  rcases le_total (g^2 * P) D.mStar with hstar | hstar
  · rw [D.rate_fifth hp hstar, he, ← fifth_sum D.pos hpos hv]
    exact phase D.pos D.lt_one hv le_rfl
  · rw [D.rate_sixth hstar, he, ← sixth_sum D.pos D.lt_one hpos]
    exact phase D.pos D.lt_one (cap_pos D.pos D.lt_one).le
      ((cap_le_privatePower_iff D.pos).mpr (le_of_mul_le_mul_left hstar (sq_pos_of_pos D.pos)))

/-- At zero budget every phase of positive duration is silent. -/
theorem zero_bound (hR : R ∈ sums g 0) : R ≤ 0 := by
  obtain ⟨θ,A,r,p,q,hθ,hθ1,hr,hA,hp,hq,hpow,w,hw,rfl⟩ := hR
  have h₁ := mul_nonneg (sub_nonneg.mpr hθ1) (hr.trans hA)
  have h₂ := mul_nonneg hθ (add_nonneg hp hq)
  have hsym : (1-θ)*(rows g A A r r).D = 0 := by
    rcases mul_eq_zero.mp (show (1-θ)*A = 0 by linarith only [hpow,h₁,h₂]) with h | h
    · rw [h, zero_mul]
    · have hr0 : r = 0 := le_antisymm (hA.trans_eq h) hr
      simp [h,hr0,Rows.D,rows]
  have hex : θ*(rows g p q p 0).D = 0 := by
    rcases mul_eq_zero.mp (show θ*(p+q) = 0 by linarith only [hpow,h₁,h₂]) with h | h
    · rw [h, zero_mul]
    · have hp0 : p = 0 := by linarith only [h,hp,hq]
      have hq0 : q = 0 := by linarith only [h,hp,hq]
      simp [hp0,hq0,Rows.D,rows]
  have hd := hw.sum_le_D
  rw [Gaussian.schedule_D,hsym,hex] at hd
  linarith only [hd]

theorem B_eq_rate (D : Plan g) (ha : a^2 = g) (hb : b^2 = g) (hP : 0 ≤ P)
    (hcap : Operational.sumCapacity a b P P = D.rate (g^2 * P)) :
    PaperFourth.B g P = D.rate (g^2 * P) := by
  have hmax : IsGreatest (sums g P) (D.rate (g^2 * P)) := by
    refine ⟨mem D hP, ?_⟩
    intro R hR
    rw [← hcap]
    rcases hP.eq_or_lt with he | h
    · subst P
      exact (zero_bound hR).trans (Operational.sumCapacity_nonneg a b le_rfl le_rfl)
    · exact PaperFourth.le_sumCapacity ha hb h hR
  exact hmax.csSup_eq

end Six.PaperAttainment
