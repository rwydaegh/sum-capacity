import Six.OutputErrorSubdivide

/-! # Integrating a bound on supporting slopes

Only the supporting function is differentiated. The entropy can be
merely continuous, and none of the supports have to be chosen
measurably as functions of the variance.
-/

noncomputable section
namespace Six.OutputError

open Set Real

def Supported (A : Set ℝ) (F : ℝ → ℝ) (z d : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, HasDerivAt G d z ∧ ∀ t ∈ A, G t - G z ≤ F t - F z

theorem Supported.add {A : Set ℝ} {F G : ℝ → ℝ} {z d e : ℝ}
    (h : Supported A F z d) (hg : HasDerivAt G e z) :
    Supported A (fun x => F x + G x) z (d+e) := by
  obtain ⟨H,hh,ht⟩ := h
  exact ⟨_,hh.add hg,fun t hm => by simp only [Pi.add_apply]; linarith only [ht t hm]⟩

theorem supported_compare {a b x y : ℝ} {F : ℝ → ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hc : ContinuousOn F (Icc a b))
    (h : ∀ z ∈ Icc a b, ∃ d, Supported (Icc a b) F z d ∧ 0 ≤ (x-z)*d) :
    F y ≤ F x := by
  by_contra! hgt
  have hn : y ≠ x := fun he => hgt.ne (congrArg F he.symm)
  let r := (F y-F x)/(2*(y-x)^2)
  have hr : 0 < r := div_pos (sub_pos.mpr hgt)
    (mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  let P (t : ℝ) := r*(t-x)^2
  have he : P y = (F y-F x)/2 := by
    have hh := sub_ne_zero.mpr hn
    unfold P r
    field_simp
  have hp : Continuous P := by unfold P; fun_prop
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ (hc.sub hp.continuousOn)
  have hz' : z ≠ x := by
    intro heq
    have hh : F y-P y ≤ F z-P z := hm hy
    rw [heq,he,show P x = 0 by simp [P]] at hh
    linarith only [hh,hgt]
  obtain ⟨d,⟨G,hG,hg⟩,hd⟩ := h z hz
  have hm' : IsMaxOn (fun t => G t - P t) (Icc a b) z := by
    intro t ht
    have ht' : F t-P t ≤ F z-P z := hm ht
    change G t-P t ≤ G z-P z
    linarith only [ht',hg t ht]
  have hP : HasDerivAt P (r * (2*(z-x))) z := by
    refine ((((hasDerivAt_id' z).sub_const x).pow 2).const_mul r).congr_deriv ?_
    norm_num
  have hh := hm'.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hG.sub hP).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset hz hx))
  change (x-z)*(d-r*(2*(z-x))) ≤ 0 at hh
  linarith only [hh,hd,mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hz'))]

theorem supported_heat {a b : ℝ} {F J : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b))
    (hs : ∀ t ∈ Icc a b, Supported (Icc a b) F t (-J t))
    (hm : AntitoneOn J (Icc a b)) :
    (b-a)*J b ≤ F a-F b ∧ F a-F b ≤ (b-a)*J a := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hh (t) := hc.add (continuous_id.mul (continuous_const (y := J t))).continuousOn
  have ht (x : ℝ) (z) (hz : z ∈ Icc a b) :=
    (hs z hz).add ((hasDerivAt_id' z).mul_const (J x))
  constructor
  · have hh' := supported_compare ha hb (hh b) (fun z hz =>
      ⟨_,ht b z hz, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.1)
        (by linarith only [hm hz hb hz.2])⟩)
    change F b + b*J b ≤ F a + a*J b at hh'
    linarith only [hh']
  · have hh' := supported_compare hb ha (hh a) (fun z hz =>
      ⟨_,ht a z hz,mul_nonneg (sub_nonneg.mpr hz.2)
        (by linarith only [hm ha hz hz.1])⟩)
    change F a + a*J a ≤ F b + b*J a at hh'
    linarith only [hh']

end Six.OutputError
