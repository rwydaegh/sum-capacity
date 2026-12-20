import Six.Schedule
import Six.Slope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Order.Monotone.Union

/-! The fourth rate as a function of the power budget. The inverse
parametrization is used only on the closed interval of contacts.
In particular its endpoint derivatives are one-sided. -/
noncomputable section
namespace Six.Plan

open Real Filter Set
open scoped Topology

variable {g m : ℝ} (D : Plan g)

theorem division_lt_fourth (hm : m ∈ Ioc D.mMinus D.mPlus) :
    division (m/g^2) < D.fourth m := by
  obtain ⟨hθ, he⟩ := D.θ_spec (Ioc_subset_Icc_self hm)
  have ht : D.θ m < 1 := by
    refine lt_of_le_of_ne hθ.2 fun hv => ?_
    rw [hv] at he
    exact hm.1.ne he
  have h := D.adm.division_lt_mixedRate D.separation ⟨hθ.1, ht⟩
  rw [he] at h
  exact h

theorem division_lt_rate_iff (hm : 0 < m) :
    division (m/g^2) < D.rate m ↔ m < D.mS ∨ D.mMinus < m := by
  constructor
  · intro h
    by_contra! h'
    exact h.ne (D.rate_division h'.1 h'.2).symm
  · rintro (h|h)
    · exact D.division_lt_low hm h
    · rcases le_total m D.mPlus with h'|h'
      · rw [D.rate_fourth h.le h']
        exact D.division_lt_fourth ⟨h,h'⟩
      · exact D.division_lt_high h'

theorem division_eq_rate_iff (hm : 0 < m) :
    division (m/g^2) = D.rate m ↔ m ∈ Icc D.mS D.mMinus := by
  refine ⟨fun h => ?_, fun h => (D.rate_division h.1 h.2).symm⟩
  have h' := mt (D.division_lt_rate_iff hm).mpr (not_lt.mpr h.ge)
  exact ⟨le_of_not_gt (fun hl => h' (.inl hl)), le_of_not_gt (fun hr => h' (.inr hr))⟩

theorem θ_strictAnti : StrictAntiOn D.θ (Icc D.mMinus D.mPlus) := by
  intro x hx y hy hxy
  obtain ⟨hx', he⟩ := D.θ_spec hx
  obtain ⟨hy', hf⟩ := D.θ_spec hy
  exact lt_of_not_ge fun h => hxy.not_ge (hf.symm.trans_le
    ((D.adm.strictAnti.antitoneOn hx' hy' h).trans_eq he))

theorem θ_continuous : ContinuousOn D.θ (Icc D.mMinus D.mPlus) := by
  let f : Icc (0:ℝ) 1 → ℝ := fun v => budget D.z D.s D.t g v
  let q : Icc D.mMinus D.mPlus → Icc (0:ℝ) 1 :=
    fun m => ⟨D.θ m, (D.θ_spec m.2).1⟩
  have hf : Continuous f := D.adm.continuous.domRestrict
  have hi : Function.Injective f :=
    fun x y h => Subtype.ext (D.adm.strictAnti.injOn x.2 y.2 h)
  have he : f ∘ q = Subtype.val := funext fun m => (D.θ_spec m.2).2
  have hq : Continuous q := by
    rw [(hf.isClosedEmbedding hi).isEmbedding.continuous_iff, he]
    exact continuous_subtype_val
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hq)

private theorem inverse_within {f q : ℝ → ℝ} {a d : ℝ} {S : Set ℝ}
    (ha : a ∈ S) (hc : ContinuousWithinAt q S a)
    (hf : HasDerivAt f d (q a)) (hd : d ≠ 0) (he : ∀ x ∈ S, f (q x) = x) :
    HasDerivWithinAt q d⁻¹ S a := by
  have hq : Tendsto q (𝓝[S] a) (𝓝[Set.univ] (q a)) := by rwa [nhdsWithin_univ]
  have hid := (hasDerivAt_id' a).hasDerivWithinAt (s := S)
  have hcomp : f ∘ q =ᶠ[𝓝[S] a] (fun x => x) := eventually_mem_nhdsWithin.mono he
  convert hf.hasFDerivAt.hasFDerivWithinAt.of_comp_of_leftInverse hq hid.hasFDerivWithinAt
    hcomp (f'symm := .toSpanSingleton ℝ d⁻¹) (fun _ => by simp [hd]) ha
    |>.hasDerivWithinAt using 1
  simp

theorem θ_derivWithin (hm : m ∈ Icc D.mMinus D.mPlus) :
    HasDerivWithinAt D.θ (deriv (budget D.z D.s D.t g) (D.θ m))⁻¹
      (Icc D.mMinus D.mPlus) m := by
  have hd := (D.adm.dm _ (D.θ_spec hm).1).ne
  exact inverse_within hm (D.θ_continuous m hm)
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt hd fun _ hy => (D.θ_spec hy).2

theorem fourth_derivWithin (hm : m ∈ Icc D.mMinus D.mPlus) :
    HasDerivWithinAt D.fourth (D.α (g,D.θ m)) (Icc D.mMinus D.mPlus) m := by
  have hd := D.adm.rate_deriv (D.θ_spec hm).1
  refine (hd.comp_hasDerivWithinAt m (D.θ_derivWithin hm)).congr_deriv ?_
  exact mul_inv_cancel_right₀ (D.adm.dm _ (D.θ_spec hm).1).ne _

theorem fourth_deriv (hm : m ∈ Ioo D.mMinus D.mPlus) :
    HasDerivAt D.fourth (D.α (g,D.θ m)) m :=
  (D.fourth_derivWithin (Ioo_subset_Icc_self hm)).hasDerivAt (Icc_mem_nhds hm.1 hm.2)

theorem fourth_slope_strictAnti :
    StrictAntiOn (fun m => D.α (g,D.θ m)) (Icc D.mMinus D.mPlus) :=
  fun _ hx _ hy hxy => D.adm.slope_strictMono (D.θ_spec hy).1 (D.θ_spec hx).1
    (D.θ_strictAnti hx hy hxy)

/-- The second derivative uses only first derivatives of the implicit
solution and of its inverse. -/
theorem fourth_curvature (hm : m ∈ Ioo D.mMinus D.mPlus) :
    deriv (deriv D.fourth) m =
      deriv (fun v => D.α (g,v)) (D.θ m) / deriv (budget D.z D.s D.t g) (D.θ m) ∧
    deriv (deriv D.fourth) m < 0 := by
  have hc := Ioo_subset_Icc_self hm
  have hv := (D.θ_spec hc).1
  have hp := D.adm.slope_pos hv
  have hn := D.adm.dm _ hv
  have he : deriv D.fourth =ᶠ[𝓝 m] fun x => D.α (g,D.θ x) :=
    (isOpen_Ioo.eventually_mem hm).mono fun _ hx => (D.fourth_deriv hx).deriv
  have hd := (D.θ_derivWithin hc).hasDerivAt (Icc_mem_nhds hm.1 hm.2)
  have hh := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt.comp m hd
  rw [(hh.congr_of_eventuallyEq he).deriv, ← div_eq_mul_inv]
  exact ⟨rfl, div_neg_of_pos_of_neg hp hn⟩

/-- Slope in scaled power. The explicit derivative from each side of
a joint endpoint gives the same number. -/
def slope (m : ℝ) :=
  if m ≤ D.mL then deriv (fun y => noise g (y/g^2)) m
  else if m ≤ D.mS then D.α₀
  else if m ≤ D.mMinus then deriv (fun y => division (y/g^2)) m
  else if m ≤ D.mPlus then D.α (g,D.θ m)
  else if m ≤ D.mStar then deriv (fun y => fifth g (y/g^2)) m
  else deriv (fun y => sixth g (y/g^2)) m

theorem slope_noise (hm : m ≤ D.mL) : D.slope m = deriv (fun y => noise g (y/g^2)) m := by
  rw [slope, ite_eq_left hm]

theorem slope_affine (h₁ : D.mL ≤ m) (h₂ : m ≤ D.mS) : D.slope m = D.α₀ := by
  rcases h₁.eq_or_lt with he|hl
  · rw [← he, D.slope_noise le_rfl]
    exact (low_tangent D.pos D.low.private_pos.le D.low.single_pos.le
      D.low.stationary D.low.single).1.deriv
  rw [slope, ite_eq_right hl.not_ge, ite_eq_left h₂]

theorem slope_division (h₁ : D.mS ≤ m) (h₂ : m ≤ D.mMinus) :
    D.slope m = deriv (fun y => division (y/g^2)) m := by
  rcases h₁.eq_or_lt with he|hl
  · rw [← he, D.slope_affine D.mL_lt_mS.le le_rfl]
    exact (low_tangent D.pos D.low.private_pos.le D.low.single_pos.le
      D.low.stationary D.low.single).2.deriv.symm
  rw [slope, ite_eq_right (D.mL_lt_mS.trans hl).not_ge, ite_eq_right hl.not_ge, ite_eq_left h₂]

theorem slope_fourth (h₁ : D.mMinus ≤ m) (h₂ : m ≤ D.mPlus) :
    D.slope m = D.α (g,D.θ m) := by
  rcases h₁.eq_or_lt with he|hl
  · have hv : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
    have hg := D.pos
    have hs := D.adm.s_pos 1 hv
    have ht := D.adm.t_nonneg 1 hv
    rw [← he, D.slope_division D.mS_lt_mMinus.le le_rfl, mMinus, D.θ_budget hv]
    exact ((D.adm.tie 1 hv).left_join hg D.lt_one hs (by positivity)
      (by unfold Zs; positivity)).2.deriv
  have hs := D.mS_lt_mMinus.trans hl
  rw [slope, ite_eq_right (D.mL_lt_mS.trans hs).not_ge, ite_eq_right hs.not_ge,
    ite_eq_right hl.not_ge, ite_eq_left h₂]

theorem slope_fifth (h₁ : D.mPlus ≤ m) (h₂ : m ≤ D.mStar) :
    D.slope m = deriv (fun y => fifth g (y/g^2)) m := by
  rcases h₁.eq_or_lt with he|hl
  · have hv : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    rw [← he, D.slope_fourth D.mMinus_lt_mPlus.le le_rfl, mPlus, D.θ_budget hv]
    exact ((D.adm.tie 0 hv).right_join D.pos D.lt_one
      (D.adm.r_pos 0 hv).le (D.adm.r_lt 0 hv)).2.deriv.symm
  have hn := D.mMinus_lt_mPlus.trans hl
  have hs := D.mS_lt_mMinus.trans hn
  rw [slope, ite_eq_right (D.mL_lt_mS.trans hs).not_ge, ite_eq_right hs.not_ge,
    ite_eq_right hn.not_ge, ite_eq_right hl.not_ge, ite_eq_left h₂]

theorem slope_sixth (hm : D.mStar ≤ m) :
    D.slope m = deriv (fun y => sixth g (y/g^2)) m := by
  rcases hm.eq_or_lt with he|hl
  · rw [← he, D.slope_fifth D.mPlus_lt_mStar.le le_rfl]
    obtain ⟨_, _, h₁, h₂⟩ := last_join D.pos D.lt_one
    exact h₁.deriv.trans h₂.deriv.symm
  have hp := D.mPlus_lt_mStar.trans hl
  have hn := D.mMinus_lt_mPlus.trans hp
  have hs := D.mS_lt_mMinus.trans hn
  rw [slope, ite_eq_right (D.mL_lt_mS.trans hs).not_ge, ite_eq_right hs.not_ge,
    ite_eq_right hn.not_ge, ite_eq_right hp.not_ge, ite_eq_right hl.not_ge]

private theorem on_closed {f : ℝ → ℝ} {a d : ℝ} {S : Set ℝ} (hc : IsClosed S)
    (h : a ∈ S → HasDerivWithinAt f d S a) : HasDerivWithinAt f d S a := by
  by_cases ha : a ∈ S
  · exact h ha
  · rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.of_notMem_closure (by rwa [hc.closure_eq])

/-- The six closed pieces have consistent derivatives at all five joins. -/
theorem rate_deriv (hm : 0 ≤ m) : HasDerivAt D.rate (D.slope m) m := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := D.mStar),
    ← Iic_union_Icc_eq_Iic D.mPlus_lt_mStar.le,
    ← Iic_union_Icc_eq_Iic D.mMinus_lt_mPlus.le,
    ← Iic_union_Icc_eq_Iic D.mS_lt_mMinus.le, ← Iic_union_Icc_eq_Iic D.mL_lt_mS.le]
  refine (((((HasDerivWithinAt.union ?_ ?_).union ?_).union ?_).union ?_).union ?_)
  · refine on_closed isClosed_Iic fun hx => ?_
    rw [D.slope_noise hx]
    exact (hasDerivAt_noise D.pos hm).differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_mem
      (fun _ hy => D.rate_noise hy) hx
  · refine on_closed isClosed_Icc fun hx => ?_
    rw [D.slope_affine hx.1 hx.2]
    have h : HasDerivAt D.affine D.α₀ m := by
      refine ((((hasDerivAt_id' m).const_mul D.α₀).const_add
        (-log g)).add_const (WL g D.α₀ D.p / 2)).congr_deriv (mul_one _)
    exact h.hasDerivWithinAt.congr_of_mem (fun _ hy => D.rate_affine hy.1 hy.2) hx
  · refine on_closed isClosed_Icc fun hx => ?_
    rw [D.slope_division hx.1 hx.2]
    exact (hasDerivAt_division D.pos hm).differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_mem
      (fun _ hy => D.rate_division hy.1 hy.2) hx
  · refine on_closed isClosed_Icc fun hx => ?_
    rw [D.slope_fourth hx.1 hx.2]
    exact (D.fourth_derivWithin hx).congr_of_mem (fun _ hy => D.rate_fourth hy.1 hy.2) hx
  · refine on_closed isClosed_Icc fun hx => ?_
    rw [D.slope_fifth hx.1 hx.2]
    exact (hasDerivAt_fifth D.pos hm).differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_mem
      (fun _ hy => D.rate_fifth hy.1 hy.2) hx
  · refine on_closed isClosed_Ici fun hx => ?_
    rw [D.slope_sixth hx]
    exact (hasDerivAt_sixth D.pos hm).differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_mem
      (fun _ hy => D.rate_sixth hy) hx

theorem slope_pos (hm : 0 ≤ m) : 0 < D.slope m := by
  rcases le_total m D.mL with h|h
  · rw [D.slope_noise h, (hasDerivAt_noise D.pos hm).deriv]
    have hg := D.pos
    positivity
  rcases le_total m D.mS with h'|h'
  · rw [D.slope_affine h h']
    exact D.low.slope_pos
  rcases le_total m D.mMinus with hn|hn
  · rw [D.slope_division h' hn]
    exact division_slope_pos D.pos hm
  rcases le_total m D.mPlus with hp|hp
  · rw [D.slope_fourth hn hp]
    have hv := (D.θ_spec ⟨hn,hp⟩).1
    have hu := D.adm.slope_strictMono.monotoneOn (left_mem_Icc.mpr zero_le_one) hv hv.1
    have h0 := fifth_slope_pos D.pos (hm.trans hp)
    rw [← D.slope_fifth le_rfl D.mPlus_lt_mStar.le, D.slope_fourth D.mMinus_lt_mPlus.le le_rfl,
      mPlus, D.θ_budget (left_mem_Icc.mpr zero_le_one)] at h0
    exact h0.trans_le hu
  rcases le_total m D.mStar with hs|hs
  · rw [D.slope_fifth hp hs]
    exact fifth_slope_pos D.pos hm
  · rw [D.slope_sixth hs]
    exact sixth_slope_pos D.pos hm

theorem rate_strictMono : StrictMonoOn D.rate (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun _ hx => (D.rate_deriv hx).continuousAt.continuousWithinAt) ?_
  intro m hm
  have ht := interior_subset hm
  rw [(D.rate_deriv ht).deriv]
  exact D.slope_pos ht

section Monotonicity

private theorem anti_extend {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hl : StrictAntiOn f (Icc a b)) (hr : StrictAntiOn f (Ici b)) :
    StrictAntiOn f (Ici a) := by
  rw [← Icc_union_Ici_eq_Ici h]
  exact hl.union hr (isGreatest_Icc h) isLeast_Ici

theorem slope_strictAnti_low : StrictAntiOn D.slope (Icc 0 D.mL) := by
  intro x hx y hy hxy
  rw [D.slope_noise hx.2, D.slope_noise hy.2]
  exact noise_slope_strictAnti D.pos hx.1 hy.1 hxy

theorem slope_strictAnti_high : StrictAntiOn D.slope (Ici D.mS) := by
  have hs := D.mL_pos.trans D.mL_lt_mS
  have hp := (hs.trans D.mS_lt_mMinus).trans D.mMinus_lt_mPlus
  apply anti_extend D.mS_lt_mMinus.le
  · intro x hx y hy hxy
    rw [D.slope_division hx.1 hx.2, D.slope_division hy.1 hy.2]
    exact division_slope_strictAnti D.pos (hs.le.trans hx.1) (hs.le.trans hy.1) hxy
  apply anti_extend D.mMinus_lt_mPlus.le
  · exact D.fourth_slope_strictAnti.congr fun _ hx => (D.slope_fourth hx.1 hx.2).symm
  apply anti_extend D.mPlus_lt_mStar.le
  · intro x hx y hy hxy
    rw [D.slope_fifth hx.1 hx.2, D.slope_fifth hy.1 hy.2]
    exact fifth_slope_strictAnti D.pos (hp.le.trans hx.1) (hp.le.trans hy.1) hxy
  · intro x hx y hy hxy
    rw [D.slope_sixth hx, D.slope_sixth hy]
    have h := (hp.trans D.mPlus_lt_mStar).le
    exact sixth_slope_strictAnti D.pos (h.trans hx) (h.trans hy) hxy

theorem slope_antitone : AntitoneOn D.slope (Ici 0) := by
  have hmid : AntitoneOn D.slope (Icc D.mL D.mS) := by
    intro x hx y hy _
    rw [D.slope_affine hx.1 hx.2, D.slope_affine hy.1 hy.2]
  have h := hmid.union_right D.slope_strictAnti_high.antitoneOn
    (isGreatest_Icc D.mL_lt_mS.le) isLeast_Ici
  rw [Icc_union_Ici_eq_Ici D.mL_lt_mS.le] at h
  rw [← Icc_union_Ici_eq_Ici D.mL_pos.le]
  exact D.slope_strictAnti_low.antitoneOn.union_right h (isGreatest_Icc D.mL_pos.le) isLeast_Ici

/-- Two distinct budgets have equal slopes precisely when the entire
interval between them belongs to the affine segment. -/
theorem slope_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    D.slope x = D.slope y ↔ D.mL ≤ x ∧ y ≤ D.mS := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · by_contra! hL
    have hu := lt_min hxy hL
    have hlt := D.slope_strictAnti_low ⟨hx, hL.le⟩
      ⟨hx.trans hu.le, min_le_right _ _⟩ hu
    exact ((D.slope_antitone (hx.trans hu.le) (hx.trans hxy.le)
      (min_le_left _ _)).trans_lt hlt).ne h.symm
  · by_contra! hS
    have hu := max_lt hxy hS
    have hlt := D.slope_strictAnti_high (le_max_right x D.mS) hS.le hu
    exact (hlt.trans_le (D.slope_antitone hx (hx.trans (le_max_left _ _))
      (le_max_left _ _))).ne h.symm
  · rw [D.slope_affine h.1 (hxy.le.trans h.2), D.slope_affine (h.1.trans hxy.le) h.2]

end Monotonicity

section Continuity

private theorem cont_extend {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hl : ContinuousOn f (Icc a b)) (hr : ContinuousOn f (Ici b)) :
    ContinuousOn f (Ici a) := by
  rw [← Icc_union_Ici_eq_Ici h]
  exact hl.union_of_isClosed hr isClosed_Icc isClosed_Ici

theorem slope_continuous : ContinuousOn D.slope (Ici 0) := by
  have hg := D.pos
  have hs := D.mL_pos.trans D.mL_lt_mS
  have hp := (hs.trans D.mS_lt_mMinus).trans D.mMinus_lt_mPlus
  apply cont_extend D.mL_pos.le
  · have hc : ContinuousOn (fun m => 1 / (g*((1+g)*(m/g)+g)*(1+m/g))) (Icc 0 D.mL) := by
      intro m hm
      have hm' := hm.1
      fun_prop (disch := positivity)
    refine hc.congr fun m hm => ?_
    rw [D.slope_noise hm.2, (hasDerivAt_noise hg hm.1).deriv]
  apply cont_extend D.mL_lt_mS.le
  · exact (continuousOn_const (c := D.α₀)).congr fun _ hx => D.slope_affine hx.1 hx.2
  apply cont_extend D.mS_lt_mMinus.le
  · have hc : ContinuousOn (fun m => 1/(2*m+g^2)) (Icc D.mS D.mMinus) := by
      intro m hm
      have hm' := hs.trans_le hm.1
      fun_prop (disch := positivity)
    refine hc.congr fun m hm => ?_
    rw [D.slope_division hm.1 hm.2, (hasDerivAt_division hg (hs.le.trans hm.1)).deriv]
  apply cont_extend D.mMinus_lt_mPlus.le
  · have ha : ContinuousOn (fun v => D.α (g,v)) (Icc (0:ℝ) 1) :=
      fun v hv => ((D.adm.regular v hv).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hc := ha.comp D.θ_continuous (fun _ hm => (D.θ_spec hm).1)
    exact hc.congr fun _ hm => D.slope_fourth hm.1 hm.2
  apply cont_extend D.mPlus_lt_mStar.le
  · have hc : ContinuousOn (fun m => 1/(K g m * (1+g*(m-1+g)))) (Icc D.mPlus D.mStar) := by
      intro m hm
      have hm' := hp.trans_le hm.1
      have hden := fifth_den_pos hg hm'.le
      unfold K
      fun_prop (disch := positivity)
    refine hc.congr fun m hm => ?_
    rw [D.slope_fifth hm.1 hm.2, (hasDerivAt_fifth hg (hp.le.trans hm.1)).deriv]
  · have hx := hp.trans D.mPlus_lt_mStar
    have hc : ContinuousOn (fun m => (1+g)/(2*K g m)) (Ici D.mStar) := by
      intro m hm
      have hm' := hx.trans_le hm
      unfold K
      fun_prop (disch := positivity)
    refine hc.congr fun m hm => ?_
    rw [D.slope_sixth hm, (hasDerivAt_sixth hg (hx.le.trans hm)).deriv]

/-- Continuous differentiability in scaled power, including all joins. -/
theorem rate_contDiffOn : ContDiffOn ℝ 1 D.rate (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici _)]
  refine ⟨fun _ hm => (D.rate_deriv hm).differentiableAt.differentiableWithinAt,
    D.slope_continuous.congr ?_⟩
  exact fun _ hm => (D.rate_deriv hm).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hm)

end Continuity

theorem rate_curvature (hm : m ∈ Ioo D.mMinus D.mPlus) :
    deriv (deriv D.rate) m =
      deriv (fun v => D.α (g,v)) (D.θ m) / deriv (budget D.z D.s D.t g) (D.θ m) ∧
    deriv (deriv D.rate) m < 0 := by
  have he : deriv D.rate =ᶠ[𝓝 m] deriv D.fourth := by
    filter_upwards [isOpen_Ioo.eventually_mem hm] with x hx
    have hp := ((D.mL_pos.trans D.mL_lt_mS).trans D.mS_lt_mMinus).trans hx.1
    rw [(D.rate_deriv hp.le).deriv, (D.fourth_deriv hx).deriv, D.slope_fourth hx.1.le hx.2.le]
  rw [he.deriv_eq]
  exact D.fourth_curvature hm

/-- Uniform control of the second derivative of the complete schedule
on the interior of its fourth interval. -/
theorem uniform_curvature {u p b : ℝ → ℝ} {α h z r s t : Plane → ℝ}
    (L : LowContact.Family u p b) (C : Curve α h z r s t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ D : Plan g,
      D.α₀ = u g ∧ D.p = p g ∧ D.s₀ = b g ∧ D.α = α ∧ D.h = h ∧ D.z = z ∧
        D.r = r ∧ D.s = s ∧ D.t = t ∧
        ∀ m ∈ Ioo D.mMinus D.mPlus, |deriv (deriv D.rate) m| ≤ B*g := by
  obtain ⟨B,hB,hb⟩ := C.curvature_bound
  refine ⟨B,hB,?_⟩
  filter_upwards [hb, eventually_plan_of_family L C] with g h H
  obtain ⟨D, hu, hp, hb, hα, hh, hz, hr, hs, ht⟩ := H
  refine ⟨D,hu,hp,hb,hα,hh,hz,hr,hs,ht,?_⟩
  intro m hm
  rw [(D.rate_curvature hm).1,hα,hz,hs,ht]
  exact h _ (D.θ_spec (Ioo_subset_Icc_self hm)).1

end Six.Plan
