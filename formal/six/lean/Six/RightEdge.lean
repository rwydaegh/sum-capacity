import Six.Curve
import Six.Near

/-! Continuation of the stationary prices to powers above the upper
end of the mixture. The unused phase is evaluated at the same pair
of multipliers as the active phase. -/
noncomputable section

namespace Six

open Filter Real Set
open scoped Topology

def rightR (g m : ℝ) := m-1+g
def rightA (g m : ℝ) := 1/((1+g*rightR g m)*K g m)
def rightH (g m : ℝ) := rightR g m/((1-g)*(1+g*rightR g m))
def rightParams (g m : ℝ) : Params := (g,rightA g m,rightH g m)
def rightWA (g m : ℝ) := WA g (rightA g m) (rightH g m) m (rightR g m)
def rightWS (s t : Params → ℝ) (g m : ℝ) :=
  WS g (rightA g m) (rightH g m) (s (rightParams g m)) (t (rightParams g m))

namespace RightEdge

variable {s t : Params → ℝ}

private abbrev base : Plane := (0,exp 1)
private abbrev param (u : Plane) := rightParams u.1 u.2

private theorem base_mem : exp 1 - 1 ∈ spanH :=
  ⟨by linarith [exp_one_gt_two], le_rfl⟩

private theorem param_base : param base = priceBase (exp 1-1) := by
  simp [param, priceBase, rightParams, rightR, rightA, rightH, K]

private theorem smooth_R : ContDiffAt ℝ 1 (fun u : Plane => rightR u.1 u.2) base := by
  unfold rightR
  fun_prop

private theorem smooth_A : ContDiffAt ℝ 1 (fun u : Plane => rightA u.1 u.2) base := by
  have hr := smooth_R
  unfold rightA K
  fun_prop (disch := simp)

private theorem smooth_H : ContDiffAt ℝ 1 (fun u : Plane => rightH u.1 u.2) base := by
  have hr := smooth_R
  unfold rightH
  fun_prop (disch := simp)

private theorem smooth_params : ContDiffAt ℝ 1 param base :=
  contDiffAt_fst.prodMk (smooth_A.prodMk smooth_H)

private theorem param_limit : Tendsto param (𝓝 base) (𝓝 (priceBase (exp 1-1))) := by
  rw [← param_base]
  exact smooth_params.continuousAt

private theorem smooth_powers (S : Single s t) :
    ContDiffAt ℝ 1 (s ∘ param) base ∧ ContDiffAt ℝ 1 (t ∘ param) base := by
  obtain ⟨hs,ht,_,_⟩ := (S.regular _ base_mem).self_of_nhds
  rw [← param_base] at hs ht
  exact ⟨hs.comp base smooth_params, ht.comp base smooth_params⟩

private theorem initial (S : Single s t) :
    (s ∘ param) base = exp 1 ∧ (t ∘ param) base = exp 1*(exp 1-2) := by
  obtain ⟨hs,ht⟩ := (S.initial _ base_mem).self_of_nhds
  simp [param_base, priceBase, hs, ht]
  ring

/-- At the zero-gain end of this continuation, the unused phase has
strictly positive common power. Both variables tend to their limits jointly. -/
theorem limits (S : Single s t) :
    Tendsto (fun u : Plane => rightParams u.1 u.2) (𝓝 (0, exp 1))
      (𝓝 (priceBase (exp 1-1))) ∧
    Tendsto (fun u : Plane => s (rightParams u.1 u.2)) (𝓝 (0, exp 1)) (𝓝 (exp 1)) ∧
    Tendsto (fun u : Plane => t (rightParams u.1 u.2)) (𝓝 (0, exp 1)) (𝓝 (exp 1*(exp 1-2))) := by
  obtain ⟨hs,ht⟩ := smooth_powers S
  obtain ⟨hs0,ht0⟩ := initial S
  have hs' := hs.continuousAt.tendsto
  have ht' := ht.continuousAt.tendsto
  rw [hs0] at hs'
  rw [ht0] at ht'
  exact ⟨param_limit,hs',ht'⟩

private theorem smooth_WA : ContDiffAt ℝ 1 (fun u : Plane => rightWA u.1 u.2) base := by
  have ha := smooth_A
  have hh := smooth_H
  have hr := smooth_R
  unfold rightWA WA JA Z K
  have hr0 : 0 < rightR base.1 base.2 := by change 0 < exp 1-1+0; linarith [exp_one_gt_two]
  have he : 0 < base.2 := exp_pos _
  have h0 : 0 ≤ base.1 := le_rfl
  fun_prop (disch := positivity)

private theorem smooth_single {a b y v : Plane → ℝ}
    (ha : ContDiffAt ℝ 1 a base) (hb : ContDiffAt ℝ 1 b base)
    (hy : ContDiffAt ℝ 1 y base) (hv : ContDiffAt ℝ 1 v base)
    (hy0 : 0 < y base) (hv0 : 0 < v base) :
    ContDiffAt ℝ 1 (fun u : Plane => WS u.1 (a u) (b u) (y u) (v u)) base := by
  have h0 : 0 ≤ base.1 := le_rfl
  unfold WS JS Zs
  fun_prop (disch := positivity)

private theorem smooth_WS (S : Single s t) :
    ContDiffAt ℝ 1 (fun u : Plane => rightWS s t u.1 u.2) base := by
  obtain ⟨hs,ht⟩ := smooth_powers S
  obtain ⟨hs0,ht0⟩ := initial S
  have hpos : 0 < exp 1-2 := by linarith [exp_one_gt_two]
  exact smooth_single smooth_A smooth_H hs ht ((exp_pos 1).trans_eq hs0.symm)
    ((mul_pos (exp_pos _) hpos).trans_eq ht0.symm)

private theorem WA_zero : rightWA 0 =ᶠ[𝓝 (exp 1)] fun m => 2 * (log m-1) := by
  filter_upwards [eventually_gt_nhds (exp_pos 1)] with m hm
  simp [rightWA, WA, rightA, K, Z]
  field_simp

private theorem WS_zero (S : Single s t) :
    rightWS s t 0 =ᶠ[𝓝 (exp 1)] fun m => log m-1 := by
  have hp : Tendsto (fun m => (rightA 0 m, rightH 0 m)) (𝓝 (exp 1))
      (𝓝 ((exp 1)⁻¹,exp 1-1)) := by
    have hu : Tendsto (fun m => ((0:ℝ),m)) (𝓝 (exp 1)) (𝓝 base) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (param_limit.comp hu).snd_nhds
  filter_upwards [hp.eventually (S.initial _ base_mem), eventually_gt_nhds (exp_pos 1)]
    with m hm hm'
  have he : s (rightParams 0 m) = 1 / rightA 0 m := hm.1
  simp [rightWS, WS, Zs, he, rightA, K, hm'.ne']

private theorem deriv_near {f : Plane → ℝ} {a d : ℝ} (hf : ContDiffAt ℝ 1 f base)
    (hd : HasDerivAt (fun m => f (0,m)) d (exp 1)) (h : a < d) :
    ∀ᶠ u in 𝓝 base, a < deriv (fun v => f (u.1,v)) u.2 := by
  have hc : ContinuousAt (fun u => fderiv ℝ f u (0,1)) base :=
    (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hD (u : Plane) (hu : ContDiffAt ℝ 1 f u) :
      HasDerivAt (fun v => f (u.1,v)) (fderiv ℝ f u (0,1)) u.2 :=
    hu.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq u.2
      ((hasDerivAt_const _ u.1).prodMk (hasDerivAt_id' u.2)) rfl
  have he : a < fderiv ℝ f base (0,1) := h.trans_eq (hd.unique (hD base hf))
  filter_upwards [hf.eventually (by simp), continuousAt_const.eventually_lt hc he] with u hu ha
  rw [(hD u hu).deriv]
  exact ha

private def gap (s t : Params → ℝ) (g m : ℝ) := rightWA g m - rightWS s t g m

private theorem derivatives (S : Single s t) :
    ∀ᶠ u in 𝓝 base, 0 < deriv (rightWA u.1) u.2 ∧
      1/(2*exp 1) < deriv (gap s t u.1) u.2 := by
  have h := (hasDerivAt_log (exp_pos 1).ne').sub_const 1
  have ha := (h.const_mul 2).congr_of_eventuallyEq WA_zero
  have hb := h.congr_of_eventuallyEq (WS_zero S)
  have he := exp_pos 1
  have hg : 1/(2*exp 1) < 2*(exp 1)⁻¹-(exp 1)⁻¹ := by field_simp; norm_num
  exact (deriv_near smooth_WA ha (by positivity)).and
    (deriv_near (smooth_WA.sub (smooth_WS S)) (ha.sub hb) hg)

private theorem neighborhood (S : Single s t) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 base, 0 < u.1 →
      Near δ u.1 (rightA u.1 u.2) (rightH u.1 u.2) u.2 (rightR u.1 u.2)
        (s (param u)) (t (param u)) := by
  have ha : Tendsto (fun u : Plane => rightA u.1 u.2) (𝓝 base) (𝓝 (exp 1)⁻¹) :=
    param_limit.snd_nhds.fst_nhds
  have hh : Tendsto (fun u : Plane => rightH u.1 u.2) (𝓝 base) (𝓝 (exp 1-1)) :=
    param_limit.snd_nhds.snd_nhds
  have hr : Tendsto (fun u : Plane => rightR u.1 u.2) (𝓝 base) (𝓝 (exp 1-1)) := by
    simpa [rightR] using smooth_R.continuousAt.tendsto
  obtain ⟨_,hs',ht'⟩ := limits S
  have he := exp_one_gt_two
  have he' := exp_one_lt_three
  have hu : 0 < exp 1*(exp 1-2) := mul_pos (exp_pos _) (sub_pos.mpr he)
  have hv : exp 1*(exp 1-2) < 4 := by nlinarith
  have hm : Tendsto Prod.snd (𝓝 base) (𝓝 (exp 1)) := continuousAt_snd.tendsto
  have hg1 : ∀ᶠ u in 𝓝 base, u.1 < 1 :=
    continuousAt_fst.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [param_limit.eventually (S.regular _ base_mem), hg1,
    ha.eventually (Metric.ball_mem_nhds _ hδ), hm.eventually (Metric.ball_mem_nhds _ hδ),
    hs'.eventually (Metric.ball_mem_nhds _ hδ),
    hh.eventually (eventually_gt_nhds (show 1-δ < exp 1-1 by linarith)),
    hh.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hδ)),
    hr.eventually (eventually_gt_nhds (show 1/4 < exp 1-1 by linarith)),
    hr.eventually (eventually_lt_nhds (show exp 1-1 < 3 by linarith)),
    ht'.eventually (eventually_gt_nhds hu), ht'.eventually (eventually_lt_nhds hv)]
      with u hstat hg' ha hm hs hh₁ hh₂ hr₁ hr₂ ht₁ ht₂ hg
  have hA := (right_stationarity_iff (z := u.2) (r := rightR u.1 u.2)
    (α := rightA u.1 u.2) (h := rightH u.1 u.2) hg.le hg' (by linarith only [hr₁]) rfl).mpr
      ⟨rfl,rfl⟩
  simp only [Real.dist_eq] at ha hm hs
  exact ⟨⟨hA.1,hA.2,hstat.2.2.1,hstat.2.2.2⟩,ha,hm,hs,hh₁,hh₂,hr₁.le,hr₂.le,ht₁.le,ht₂.le⟩

private theorem increments {g x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ m ∈ Icc x y, 0 < deriv (rightWA g) m ∧ 1/(2*exp 1) < deriv (gap s t g) m) :
    rightWA g x ≤ rightWA g y ∧
    1/(2*exp 1) * (y-x) ≤ gap s t g y - gap s t g x := by
  have ha (m : ℝ) (hm : m ∈ Icc x y) :=
    differentiableAt_of_deriv_ne_zero (hd m hm).1.ne'
  have hb (m : ℝ) (hm : m ∈ Icc x y) :=
    differentiableAt_of_deriv_ne_zero ((show 0 < 1/(2*exp 1) by positivity).trans
      (hd m hm).2).ne'
  constructor
  · have h := strictMonoOn_of_deriv_pos (convex_Icc x y)
      (fun m hm => (ha m hm).continuousAt.continuousWithinAt)
      (fun m hm => (hd m (interior_subset hm)).1)
    exact h.monotoneOn (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  · exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
      (fun m hm => (hb m hm).continuousAt.continuousWithinAt)
      (fun m hm => (hb m (interior_subset hm)).differentiableWithinAt)
      (fun m hm => (hd m (interior_subset hm)).2.le) x (left_mem_Icc.mpr hxy) y
      (right_mem_Icc.mpr hxy) hxy

variable {α h z r : Plane → ℝ}

private abbrev along (α h : Plane → ℝ) (s : Params → ℝ) (u : Plane) := s (u.1,α u,h u)

private theorem anchor {g : ℝ} (A : Admissible α h z r (along α h s) (along α h t) g) :
    rightWA g (budget z (along α h s) (along α h t) g 0) =
      WA g (α (g,0)) (h (g,0)) (z (g,0)) (r (g,0)) ∧
    gap s t g (budget z (along α h s) (along α h t) g 0) = 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have ht := A.tie 0 h0
  obtain ⟨hr,hm,_,_,ha,hh⟩ :=
    ht.right_edge A.pos.le A.lt_one (A.r_pos 0 h0).le (A.r_lt 0 h0)
  have he : rightR g (z (g,0)) = r (g,0) := hr.symm
  have hα : rightA g (z (g,0)) = α (g,0) := by rw [rightA, he, ← ha]
  have hH : rightH g (z (g,0)) = h (g,0) := by rw [rightH, he, ← hh]
  rw [budget, hm, gap, rightWA, rightWS, rightParams, hα, hH, he]
  exact ⟨rfl,sub_eq_zero.mpr ht.price⟩

private theorem strip {P : Plane → Prop} {x : ℝ → ℝ}
    (hx : Tendsto x (𝓝 0) (𝓝 (exp 1))) (hp : ∀ᶠ u in 𝓝 base, P u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ m ∈ Icc (x g) (exp 1+ε), P (g,m) := by
  rw [show base = ((0:ℝ),exp 1) from rfl, nhds_prod_eq] at hp
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_prod_iff.mp hp
  obtain ⟨l,u,⟨hl,hu⟩,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  refine ⟨(u-exp 1)/2, by linarith, ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hU,hx.eventually (eventually_gt_nhds hl)] with g hg hg' m hm
  exact hsub (show (g,m) ∈ U ×ˢ V from ⟨hg,hI ⟨hg'.trans_le hm.1, hm.2.trans_lt (by linarith)⟩⟩)

end RightEdge

open RightEdge

variable {α h z r : Plane → ℝ} {s t : Params → ℝ}

/-- The price gap grows at a fixed positive rate above the upper
contact. The active price is bounded below by minus a constant times g. -/
theorem Curve.right_bounds
    (C : Curve α h z r (fun u => s (u.1, α u, h u)) (fun u => t (u.1, α u, h u)))
    (S : Single s t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ g : ℝ in 𝓝[>] 0,
      ∀ m ∈ Icc (z (g,0)) (exp 1+ε),
        Near δ g (rightA g m) (rightH g m) m (rightR g m)
          (s (rightParams g m)) (t (rightParams g m)) ∧
        1/(2*exp 1) * (m-z (g,0)) ≤ rightWA g m - rightWS s t g m ∧
        -(B*g) ≤ rightWA g m := by
  obtain ⟨B,hB,hprice⟩ := C.price_bound
  have he (g : ℝ) : budget z (along α h s) (along α h t) g 0 = z (g,0) := by
    simp [budget, middle]
  have hz : Tendsto (fun g : ℝ => z (g,0)) (𝓝 0) (𝓝 (exp 1)) :=
    C.right_limit.congr (fun g => he g)
  obtain ⟨ε,hε,hseg⟩ := strip hz ((neighborhood S hδ).and (derivatives S))
  refine ⟨B,ε,hB,hε,?_⟩
  filter_upwards [hprice,hseg,C.admissible] with g hp hI hA
  intro m hm
  obtain ⟨hstart,hgap⟩ := anchor (s := s) (t := t) hA
  rw [he] at hstart hgap
  obtain ⟨hinc,hsub⟩ := increments (s := s) (t := t) (g := g) hm.1
    (fun x hx => (hI x ⟨hx.1,hx.2.trans hm.2⟩).2)
  rw [hgap,sub_zero] at hsub
  have hlow := (abs_le.mp (hp 0 (left_mem_Icc.mpr zero_le_one)).1).1
  exact ⟨(hI m hm).1 hA.pos, hsub, (hlow.trans_eq hstart.symm).trans hinc⟩

/-- Uniform right-hand references for the converse. -/
theorem Curve.right_edge
    (C : Curve α h z r (fun u => s (u.1, α u, h u)) (fun u => t (u.1, α u, h u)))
    (S : Single s t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ g : ℝ in 𝓝[>] 0,
      ∀ m ∈ Icc (budget z (fun u => s (u.1, α u, h u)) (fun u => t (u.1, α u, h u)) g 0)
          (exp 1+ε),
        ∃ s₁ t₁, Near δ g (rightA g m) (rightH g m) m (rightR g m) s₁ t₁ ∧
          WS g (rightA g m) (rightH g m) s₁ t₁ ≤ rightWA g m ∧ -√g/2 ≤ rightWA g m := by
  obtain ⟨B,ε,hB,hε,hb⟩ := C.right_bounds S hδ
  have hs : Tendsto (fun g => B*√g) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (LowContact.sqrt_tendsto.mono_right nhdsWithin_le_nhds).const_mul B
  refine ⟨ε,hε,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb,hs.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with g hg0 h hg
  intro m hm
  simp only [budget, middle, sub_zero, one_mul, zero_div, zero_mul, add_zero] at hm
  obtain ⟨hn,hgap,hprice⟩ := h m hm
  refine ⟨_,_,hn,sub_nonneg.mp ((mul_nonneg (by positivity) (sub_nonneg.mpr hm.1)).trans hgap),
    le_trans ?_ hprice⟩
  have he := mul_le_mul_of_nonneg_right hg.le (sqrt_nonneg g)
  rw [mul_assoc, mul_self_sqrt (le_of_lt hg0)] at he
  linarith only [he]

end Six
