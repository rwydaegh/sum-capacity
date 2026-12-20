import Six.Schedule

/-! The three-phase Gaussian sum-rate supremum in the fourth range. -/

noncomputable section

namespace Six.PaperFourth

open Letters Real Set

/-- In the symmetric phase each sender has total power A and private power r.
In the other two phases the powers p and q carry only private and only common
messages, respectively, and the senders exchange roles. Each of those phases
has weight θ/2. All four rates are chosen after averaging the rows. -/
def sums (g P : ℝ) : Set ℝ :=
  {R | ∃ θ A r p q : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ r ∧ r ≤ A ∧ 0 ≤ p ∧ 0 ≤ q ∧
    (1-θ)*A + θ/2*(p+q) ≤ P ∧
    ∃ w : Rates, (Gaussian.schedule g θ A r p q p 0).Allows w ∧ w.sum = R}

/-- The manuscript's B_g(P), in ordinary rate units. -/
def B (g P : ℝ) : ℝ := sSup (sums g P)

variable {a b g P R θ z r s t : ℝ}

theorem le_sumCapacity (ha : a^2 = g) (hb : b^2 = g) (hP : 0 < P)
    (hR : R ∈ sums g P) : R ≤ Operational.sumCapacity a b P P := by
  obtain ⟨θ,A,r,p,q,hθ,hθ1,hr,hA,hp,hq,hpow,w,hw,rfl⟩ := hR
  obtain ⟨u,hu,hf,he⟩ := Gaussian.realize ha hb hθ hθ1 hr hA hp le_rfl le_rfl hq hpow
  have h : w.pair ∈ Operational.region a b P P :=
    Operational.forward a b hP hP 1 ⟨u,hu,hf,w,by rwa [he],rfl⟩
  rw [← w.pair_sum]
  exact Operational.le_sumCapacity a b h

theorem mixed_mem (hg : 0 < g) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hA : r ≤ z / g^2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hpow : middle θ z s g t = g^2 * P)
    (htie : (1-θ)*JA g z r + θ*JS g s t = 0) :
    mixedRate g θ z r s t ∈ sums g P := by
  let u := (1-θ)*log ((1+(1+g)*r)/(1+g*r)) + θ/2*log ((s+g^2)/g^2)
  let v := mixedRate g θ z r s t - u
  refine ⟨θ,z/g^2,r,s/g^2,t/g,hθ,hθ1,hr,hA,by positivity,by positivity,?_,
    ⟨u,v,u,v⟩,MiddleRates.split_allows hg hθ hθ1 hr hA hs ht htie,?_⟩
  · rw [MiddleRates.power hg, hpow, mul_div_cancel_left₀ _ (pow_ne_zero _ hg.ne')]
  · simp only [Rates.sum, v]
    ring

variable (D : Plan g)

/-- Both endpoints are included. The same choice of rates witnesses
membership even if one of the phase weights vanishes. -/
theorem rate_mem (hm : g^2 * P ∈ Icc D.mMinus D.mPlus) :
    D.rate (g^2 * P) ∈ sums g P := by
  rw [D.rate_fourth hm.1 hm.2]
  obtain ⟨hv, he⟩ := D.θ_spec hm
  obtain ⟨hr, hz, _, _⟩ := D.adm.physical _ hv
  exact mixed_mem D.pos hv.1 hv.2 hr.le hz.le (D.adm.s_pos _ hv).le
    (D.adm.t_nonneg _ hv) he (D.adm.tie _ hv).common

theorem B_eq_rate (ha : a^2 = g) (hb : b^2 = g)
    (hm : g^2 * P ∈ Icc D.mMinus D.mPlus)
    (hcap : Operational.sumCapacity a b P P = D.rate (g^2 * P)) :
    B g P = D.rate (g^2 * P) := by
  have hm0 := ((D.mL_pos.trans D.mL_lt_mS).trans D.mS_lt_mMinus).trans_le hm.1
  have hP : 0 < P := pos_of_mul_pos_right hm0 (sq_nonneg g)
  have hmax : IsGreatest (sums g P) (D.rate (g^2 * P)) :=
    ⟨rate_mem D hm, fun _ hR => (le_sumCapacity ha hb hP hR).trans_eq hcap⟩
  exact hmax.csSup_eq

end Six.PaperFourth
