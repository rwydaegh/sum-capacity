import Six.Euler
import Six.HeatFlow
import Six.SplitInfo

/-! The quantitative divergence gain needed when the private
power is comparable to the unit noise variance. -/

noncomputable section
namespace Six.Euler
open Set

variable {q l h c z : ℝ} {D J : ℝ → ℝ}

/-- The correlation factor at the unit observation is at most 3/4.
On each interval we integrate a lower bound with constant multiplier
c by comparing D to the reciprocal of the reference variance. -/
theorem reciprocal (hq : 0 < q) (hl : 0 < l) (hlh : l ≤ h)
    (hc : 0 ≤ c) (hch : c*(1-(1-h)/4) ≤ 1)
    (hD : 0 ≤ D 1) (hF : D 1 ≤ (1+q)*J 1)
    (hd : ∀ s ∈ Icc l h, HasDerivAt D (-J s) s)
    (hj : ∀ s ∈ Icc l h, (1+q)^2 * J 1 / ((q+s)^2*(1-(1-s)/4)) ≤ J s) :
    c*(1+q) * (1/(q+l)-1/(q+h))*D 1 ≤ D l - D h := by
  let k := c*(1+q)*D 1
  let f (s : ℝ) := D s - k/(q+s)
  have df (s : ℝ) (hs : s ∈ Icc l h) :
      HasDerivAt f (-J s - (0*(q+s)-k*1)/(q+s)^2) s := by
    have hp : 0 < s := hl.trans_le hs.1
    have hu : HasDerivAt (fun t => q+t) 1 s := (hasDerivAt_id' s).const_add q
    exact (hd s hs).sub ((hasDerivAt_const s k).fun_div hu (by positivity))
  have hf : AntitoneOn f (Icc l h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (df s hs).continuousAt.continuousWithinAt
    · exact fun s hs =>
        (df s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc l h := interior_subset hs
      rw [(df s hs').deriv]
      have hp : 0 < s := hl.trans_le hs'.1
      have ht : 0 < 1-(1-s)/4 := by linarith
      have ht' : c*(1-(1-s)/4) ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left (by linarith [hs'.2]) hc).trans hch
      have hks : k * (1-(1-s)/4) ≤ (1+q)^2 * J 1 := by
        unfold k
        linarith only [mul_le_mul_of_nonneg_right ht' (mul_nonneg (by positivity : 0 ≤ 1+q) hD),
          mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1+q)]
      have hk : k/(q+s)^2 ≤ J s := by
        refine le_trans ?_ (hj s hs')
        rw [le_div_iff₀ (by positivity : 0 < (q+s)^2*(1-(1-s)/4)),
          ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
        exact hks
      simp only [zero_mul, mul_one, zero_sub, neg_div, sub_neg_eq_add]
      linarith only [hk]
  have hanti := hf (left_mem_Icc.mpr hlh) (right_mem_Icc.mpr hlh) hlh
  unfold f k at hanti
  simp only [div_eq_mul_inv] at hanti ⊢
  linarith only [hanti]

theorem early_coefficient (hq : 0 < q) (hq1 : q ≤ 1)
    (hz : 0 < z) (hzq : z ≤ q/60) :
    33/(32*q) ≤ (8/7)*(1+q)*(1/(q+z)-1/(q+1/2)) +
      (1+q)*(1/(q+1/2)-1/(q+1)) := by
  have hz1 : z ≤ 1/60 := by linarith
  have h1 : 59/(61*q) ≤ (1+q)*(1/(q+z)-1/(q+1)) := by
    rw [show (1+q)*(1/(q+z)-1/(q+1)) = (1-z)/(q+z) by field_simp; ring]
    field_simp
    linarith only [hzq, mul_le_mul_of_nonneg_left hz1 hq.le]
  have h2 : 29/(61*q) ≤ (1+q)*(1/(q+z)-1/(q+1/2)) := by
    rw [show (1+q)*(1/(q+z)-1/(q+1/2)) =
      (1/2-z)/(q+z)*((1+q)/(q+1/2)) by field_simp; ring]
    have h : 29/(61*q) ≤ (1/2-z)/(q+z) := by
      field_simp
      linarith only [hzq, mul_le_mul_of_nonneg_left hz1 hq.le]
    exact h.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ 29/(61*q)).trans h)
      ((one_le_div (by positivity)).mpr (by linarith)))
  have ht : 33/(32*q) ≤ 59/(61*q) + 1/7*(29/(61*q)) := by
    field_simp
    norm_num
  linarith only [ht, h1, h2]

theorem early (hq : 0 < q) (hq1 : q ≤ 1) (hz : 0 < z) (hzq : z ≤ q/60)
    (hD : 0 ≤ D 1) (hF : D 1 ≤ (1+q)*J 1)
    (hd : ∀ s ∈ Icc z 1, HasDerivAt D (-J s) s)
    (hj : ∀ s ∈ Icc z 1, (1+q)^2 * J 1 / ((q+s)^2*(1-(1-s)/4)) ≤ J s) :
    (1+33/(32*q))*D 1 ≤ D z := by
  have hz' : z ≤ 1/2 := by linarith
  have h₁ := reciprocal (c := 8/7) hq hz hz' (by norm_num) (by norm_num)
    hD hF (fun s hs => hd s ⟨hs.1, by linarith [hs.2]⟩)
    (fun s hs => hj s ⟨hs.1, by linarith [hs.2]⟩)
  have h₂ := reciprocal (l := 1/2) (h := 1) (c := 1) hq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hD hF (fun s hs => hd s ⟨hz'.trans hs.1,hs.2⟩)
    (fun s hs => hj s ⟨hz'.trans hs.1,hs.2⟩)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (early_coefficient hq hq1 hz hzq) hD]

end Six.Euler
