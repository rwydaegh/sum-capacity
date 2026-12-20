import Six.SeparateAverage
import Six.SeparateExtreme
import Six.SeparateTangent

/-! Loss from imposing all three scalar Gaussian sum bounds before
averaging. The upper bound applies to each power allocation, so it
survives arbitrary time sharing and taking limits of rates. -/

noncomputable section
namespace Six.Separate
open Real Filter Set Letters.GaussianRows
open scoped Topology

/-- A phase in the original power units, with sum rate in nats. -/
structure Phase where
  p : ℝ
  q : ℝ
  u : ℝ
  v : ℝ
  R : ℝ

/-- Use only the three necessary sum bounds, so individual rate
constraints cannot weaken the conclusion. -/
structure Allowed (g : ℝ) (x : Phase) : Prop where
  u_nn : 0 ≤ x.u
  v_nn : 0 ≤ x.v
  u_le : x.u ≤ x.p
  v_le : x.v ≤ x.q
  S : 2*x.R ≤ (rows g x.p x.q x.u x.v).S
  T : 2*x.R ≤ (rows g x.p x.q x.u x.v).T
  D : 2*x.R ≤ (rows g x.p x.q x.u x.v).D

variable {g α w P p q u v : ℝ}

theorem allowed_of_rows (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : u ≤ p) (hq : v ≤ q)
    {r : Letters.Rates} (hr : (rows g p q u v).Allows r) :
    Allowed g ⟨p,q,u,v,r.sum⟩ :=
  ⟨hu, hv, hp, hq, hr.sum_le_S, hr.sum_le_T, hr.sum_le_D⟩

private theorem d_scale (hg : 0 < g) (hq : 0 ≤ q) (hu : 0 ≤ u) :
    d g (g^2*q) u = log g + f g u q - f g 0 u := by
  rw [d, show g+g^2*q+g*u = g * (1+u+g*q) by ring,
    log_div (by positivity) (by positivity), log_mul hg.ne' (by positivity)]
  simp [f]

private theorem j_scale (hg : 0 < g) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    j g (g^2*p) (g^2*q) u v = f g p q + f g u v - 2*f g u q := by
  rw [j, show g^2+g^2*p+g*(g^2*q) = g^2 * (1+p+g*q) by ring,
    show g+g^2*q+g*u = g * (1+u+g*q) by ring, mul_pow, mul_assoc (g^2),
    mul_div_mul_left _ _ (pow_ne_zero 2 hg.ne'),
    log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow]
  unfold f
  norm_num

theorem D_scale (hg : 0 < g) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    D g (g^2*p) (g^2*q) u v = (rows g p q u v).D + 2*log g := by
  rw [D, d_scale hg hq hu, d_scale hg hp hv]
  simp only [Letters.Rows.D, rows]
  ring

theorem J_scale (hg : 0 < g) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    J g (g^2*p) (g^2*q) u v = Gaussian.J g p q u v := by
  rw [J, j_scale hg hp hq hu hv, j_scale hg hq hp hv hu]
  simp only [Gaussian.J, Letters.Rows.S, Letters.Rows.T, Letters.Rows.D, rows]
  ring

theorem Allowed.valid {x : Phase} (hx : Allowed g x) :
    Valid g (g^2*x.p) (g^2*x.q) x.u x.v :=
  ⟨hx.u_nn, hx.v_nn, mul_le_mul_of_nonneg_left hx.u_le (sq_nonneg _),
    mul_le_mul_of_nonneg_left hx.v_le (sq_nonneg _)⟩

theorem Allowed.bound {x : Phase} (hx : Allowed g x) (hg : 0 < g) (α : ℝ) :
    2*x.R + 2*log g - α*g^2*(x.p + x.q) ≤ L g α (g^2*x.p) (g^2*x.q) x.u x.v := by
  have hp := hx.u_nn.trans hx.u_le
  have hq := hx.v_nn.trans hx.v_le
  rw [L, D_scale hg hp hq hx.u_nn hx.v_nn, J_scale hg hp hq hx.u_nn hx.v_nn,
    ← mul_add (g^2), ← mul_assoc α]
  apply sub_le_sub _ le_rfl
  apply le_min (add_le_add_left hx.D _)
  unfold Gaussian.J
  linarith only [hx.S, hx.T]

/-- Allow arbitrarily many phases and all limits of their weighted rates. -/
def rates (g P : ℝ) : Set ℝ :=
  closure {R | ∃ (n : ℕ) (x : Fin n → Phase) (c : Fin n → ℝ),
    (∀ i, Allowed g (x i)) ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧
    (∑ i, c i * (x i).p) ≤ P ∧ (∑ i, c i * (x i).q) ≤ P ∧
    R = ∑ i, c i * (x i).R}

theorem zero_mem_rates (g : ℝ) (hP : 0 ≤ P) : 0 ∈ rates g P := by
  apply subset_closure
  refine ⟨1, fun _ => ⟨0,0,0,0,0⟩, fun _ => 1, ?_, ?_⟩
  · intro _
    constructor <;> simp [Letters.Rows.S, Letters.Rows.T, Letters.Rows.D, rows, f]
  · simp [hP]

theorem average_bound (hg : 0 < g) (hα : 0 ≤ α)
    (hw : ∀ b₁ b₂ v₁ v₂, Valid g b₁ b₂ v₁ v₂ → L g α b₁ b₂ v₁ v₂ ≤ w)
    {R : ℝ} (hR : R ∈ rates g P) : R ≤ -log g + α*(g^2*P) + w/2 := by
  apply closure_minimal _ isClosed_Iic hR
  rintro _ ⟨n, x, c, hx, hc, hsum, hp, hq, rfl⟩
  have hh : ∑ i, (2*(c i * (x i).R) + c i * (2*log g) -
      α*g^2 * (c i * (x i).p + c i * (x i).q)) ≤ ∑ i, c i * w := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left
      (((hx i).bound hg α).trans (hw _ _ _ _ (hx i).valid)) (hc i)
    linarith only [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum] at hh
  rw [mem_Iic]
  linarith only [hh, mul_le_mul_of_nonneg_left (add_le_add hp hq)
    (mul_nonneg hα (sq_nonneg g))]

/-- Uniform margins for the elementary scalar price comparisons. -/
structure Bounds (g a h z r : ℝ) : Prop where
  small : g ≤ 1/1000000
  slope : |a - (exp 1)⁻¹| ≤ 1/100000
  price : -√g/100000 < WA g a h z r
  low : 1/2 ≤ h
  weight : 2*g*h < 1
  private_le : r ≤ 2

def Uniform (a h z r : Plane → ℝ) (g : ℝ) : Prop :=
  ∀ θ ∈ Icc (0:ℝ) 1, Bounds g (a (g,θ)) (h (g,θ)) (z (g,θ)) (r (g,θ))

private theorem initial_bounds {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    1/2 < h0 θ ∧ h0 θ / (1 - (exp 1)⁻¹) - 1 < 2 := by
  have he : 1 < exp 1 - 1 := by linarith [exp_one_gt_two]
  have hd : 0 < 2 - θ := by linarith [hθ.2]
  have hl := log_pos he
  have hx : 0 ≤ 2*(1-θ)/(2-θ) := div_nonneg (by linarith [hθ.2]) hd.le
  have hy : 2*(1-θ)/(2-θ) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [hθ.1])
  have hm : 1 ≤ h0 θ := one_le_exp_iff.mpr (mul_nonneg hx hl.le)
  have hn : h0 θ ≤ exp 1 - 1 :=
    (le_log_iff_exp_le (by linarith : 0 < exp 1 - 1)).mp (mul_le_of_le_one_left hl.le hy)
  have hp := sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr zero_lt_one))
  have hr : h0 θ / (1 - (exp 1)⁻¹) ≤ exp 1 := by
    rw [div_le_iff₀ hp, mul_sub, mul_one, mul_inv_cancel₀ (exp_ne_zero _)]
    exact hn
  constructor <;> linarith [exp_one_lt_d9]

variable {a h z r s t : Plane → ℝ}

private theorem near_bounds (C : Curve a h z r s t) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 (mixBase θ), |a u - (exp 1)⁻¹| < 1/100000 ∧
      1/2 < h u ∧ 2*u.1*h u < 1 ∧ r u < 2 := by
  obtain ⟨ca,ch,_,cr,-⟩ := (C.regular θ hθ).self_of_nhds
  obtain ⟨ha,hh,_,hr,-⟩ := (C.initial θ hθ).self_of_nhds
  obtain ⟨hl,hu⟩ := initial_bounds hθ
  have c₁ : ContinuousAt (fun u => |a u - (exp 1)⁻¹|) (mixBase θ) :=
    (ca.continuousAt.sub continuousAt_const).abs
  have c₂ : ContinuousAt (fun u : Plane => 2*u.1*h u) (mixBase θ) :=
    (continuousAt_const.mul continuousAt_fst).mul ch.continuousAt
  exact (c₁.eventually_lt continuousAt_const (by norm_num [mixBase, ha])).and
    ((continuousAt_const.eventually_lt ch.continuousAt (hh.symm ▸ hl)).and
      ((c₂.eventually_lt continuousAt_const (by norm_num [mixBase])).and
        (cr.continuousAt.eventually_lt continuousAt_const (hr.symm ▸ hu))))

theorem eventual_bounds (C : Curve a h z r s t) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, Uniform a h z r g := by
  obtain ⟨B,-,hprice⟩ := C.price_bound
  have hs : ∀ᶠ g : ℝ in 𝓝 0, B * √g < 1/100000 :=
    (continuousAt_const.mul continuousAt_id.sqrt).eventually_lt continuousAt_const (by norm_num)
  have hn : ∀ᶠ g : ℝ in 𝓝 0, ∀ θ ∈ Icc (0:ℝ) 1,
      |a (g,θ) - (exp 1)⁻¹| < 1/100000 ∧ 1/2 < h (g,θ) ∧
       2*g*h (g,θ) < 1 ∧ r (g,θ) < 2 :=
    isCompact_Icc.eventually_forall_of_forall_eventually (near_bounds C)
  have hg : ∀ᶠ g : ℝ in 𝓝 0, g < 1/1000000 := eventually_lt_nhds (by norm_num)
  filter_upwards [hprice, self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds,
    hn.filter_mono nhdsWithin_le_nhds, hg.filter_mono nhdsWithin_le_nhds]
    with g hw hg₀ hb hlim hg' θ hθ
  obtain ⟨ha,hl,hk,hr⟩ := hlim θ hθ
  refine ⟨hg'.le, ha.le, ?_, hl.le, hk, hr.le⟩
  have hbg := mul_lt_mul_of_pos_right hb (sqrt_pos_of_pos hg₀)
  rw [mul_assoc, mul_self_sqrt (le_of_lt hg₀)] at hbg
  linarith only [hbg, (abs_le.mp (hw θ hθ).1).1]

variable {m b₁ b₂ v₁ v₂ : ℝ}

/-- The shared phase alone cannot attain the weighted bound. At an
interior mixture its common-rate discrepancy is strictly negative. -/
theorem pointwise (F : Plan g) (H : Uniform F.α F.h F.z F.r g)
    (hm : m ∈ Ioo F.mMinus F.mPlus) (V : Valid g b₁ b₂ v₁ v₂) :
    L g (F.α (g,F.θ m)) b₁ b₂ v₁ v₂ <
      WA g (F.α (g,F.θ m)) (F.h (g,F.θ m)) (F.z (g,F.θ m)) (F.r (g,F.θ m)) := by
  obtain ⟨hθ, he⟩ := F.θ_spec (Ioo_subset_Icc_self hm)
  have B := H _ hθ
  rcases le_total b₁ (1-g) with h₁ | h₁
  · rcases le_total b₂ (1-g) with h₂ | h₂
    · exact small_lt V F.pos B.small B.slope B.price h₁ h₂
    · rw [L_swap]
      exact mixed_lt F hm V.swap h₂ h₁
  rcases le_total b₂ (1-g) with h₂ | h₂
  · exact mixed_lt F hm V h₁ h₂
  by_cases hv : 1/1000 ≤ g*v₁ ∨ 1/1000 ≤ g*v₂
  · exact large_lt V F.pos B.small B.slope B.price h₁ h₂ hv
  obtain ⟨hu₁, hu₂⟩ := not_or.mp hv
  have hr := F.adm.r_pos _ hθ
  have hz := (mul_nonneg (sq_nonneg _) hr.le).trans (F.adm.r_lt _ hθ).le
  have ht := F.adm.tie _ hθ
  obtain ⟨hw, hu⟩ := tangent ht.toStationary F.pos (B.small.trans (by norm_num))
    B.low B.weight hz hr.le B.private_le V (le_of_not_ge hu₁) (le_of_not_ge hu₂)
  rcases hw.eq_or_lt with heq | hlt
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := hu heq
    have hθ₀ : 0 < F.θ m := lt_of_le_of_ne hθ.1 fun e => by
      rw [← e] at he
      exact hm.2.ne he.symm
    apply L_shared_lt B.weight
    linarith only [ht.common, mul_lt_mul_of_pos_left (F.adm.ja_lt_js _ hθ) hθ₀]
  · exact (L_le_W (mul_nonneg F.pos.le (by linarith only [B.low])) B.weight.le _ _ _ _ _).trans_lt hlt

private theorem power_pos (F : Plan g) (hP : g^2*P ∈ Ioo F.mMinus F.mPlus) : 0 < P :=
  pos_of_mul_pos_right
    (F.mL_pos.trans (F.mL_lt_mS.trans (F.mS_lt_mMinus.trans hP.1))) (sq_nonneg _)

/-- The price gap is uniform over all allocations at a fixed interior
power. No upper bound on the number of phases appears. -/
theorem price_gap (F : Plan g) (H : Uniform F.α F.h F.z F.r g)
    (hP : g^2*P ∈ Ioo F.mMinus F.mPlus) :
    ∃ a w : ℝ, 0 < a ∧ -log g + a*(g^2*P) + w/2 < F.rate (g^2*P) ∧
      ∀ b₁ b₂ v₁ v₂, Valid g b₁ b₂ v₁ v₂ → L g a b₁ b₂ v₁ v₂ ≤ w := by
  have hα := F.slope_pos (mul_nonneg (sq_nonneg g) (power_pos F hP).le)
  rw [F.slope_fourth hP.1.le hP.2.le] at hα
  obtain ⟨b,hb,hb'⟩ := uniform_lt F.pos hα (fun _ _ _ _ => pointwise F H hP)
  refine ⟨_, b, hα, ?_, hb'⟩
  rw [fourth_price F (Ioo_subset_Icc_self hP)]
  linarith only [hb]

theorem strict_loss (F : Plan g) (H : Uniform F.α F.h F.z F.r g)
    (hP : g^2*P ∈ Ioo F.mMinus F.mPlus) : sSup (rates g P) < F.rate (g^2*P) := by
  obtain ⟨a, w, ha, hw, h⟩ := price_gap F H hP
  exact lt_of_le_of_lt (csSup_le ⟨0, zero_mem_rates g (power_pos F hP).le⟩
    (fun _ hR => average_bound F.pos ha.le h hR)) hw

theorem eventually_uniform :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ F : Plan g, Uniform F.α F.h F.z F.r g := by
  obtain ⟨_, _, _, hL⟩ := LowContact.exists_family
  obtain ⟨_, _, _, _, _, _, hC⟩ := exists_curve
  filter_upwards [eventually_plan_of_family hL hC, eventual_bounds hC] with g hF hB
  obtain ⟨F, _, _, _, ha, hh, hz, hr, -⟩ := hF
  exact ⟨F, by rw [ha, hh, hz, hr]; exact hB⟩

/-- Separate decoding loses strictly throughout the open fourth regime.
The comparison is with an achieved rate, so no converse is needed. -/
theorem loss :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ F : Plan g, ∀ P : ℝ, g^2*P ∈ Ioo F.mMinus F.mPlus →
      sSup (rates g P) < F.rate (g^2*P) ∧ ∀ a b : ℝ, a^2 = g → b^2 = g →
        sSup (rates g P) < Letters.Operational.sumCapacity a b P P := by
  filter_upwards [eventually_uniform] with g h
  obtain ⟨F, H⟩ := h
  refine ⟨F, fun P hP => ?_⟩
  have hlt := strict_loss F H hP
  exact ⟨hlt, fun _ _ ha hb => hlt.trans_le (F.le_sumCapacity ha hb (power_pos F hP).le)⟩

open MeasureTheory

/-- The gap is independent of the mixing law. This also covers countable
and continuous mixtures with integrable rates and powers. -/
theorem arbitrary_mixture (F : Plan g) (H : Uniform F.α F.h F.z F.r g)
    (hP : g^2*P ∈ Ioo F.mMinus F.mPlus) :
    ∃ B < F.rate (g^2*P), ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (x : Ω → Phase),
      (∀ᵐ i ∂μ, Allowed g (x i)) →
      Integrable (fun i => (x i).R) μ →
      Integrable (fun i => (x i).p) μ → Integrable (fun i => (x i).q) μ →
      (∫ i, (x i).p ∂μ) ≤ P → (∫ i, (x i).q ∂μ) ≤ P →
      (∫ i, (x i).R ∂μ) ≤ B := by
  obtain ⟨a, w, ha, hw, h⟩ := price_gap F H hP
  refine ⟨_, hw, ?_⟩
  intro Ω _ μ _ x hx hR hp hq hp' hq'
  have he : ∀ᵐ i ∂μ, 2*(x i).R + 2*log g - a*g^2*((x i).p + (x i).q) ≤ w := by
    filter_upwards [hx] with i hi using (hi.bound F.pos a).trans (h _ _ _ _ hi.valid)
  have hc : Integrable (fun _ : Ω => 2 * log g) μ := integrable_const _
  have hb := integral_mono_ae (((hR.const_mul 2).add hc).sub ((hp.add hq).const_mul (a*g^2)))
    (integrable_const w) he
  rw [integral_sub' ((hR.const_mul 2).add hc) ((hp.add hq).const_mul (a*g^2)),
    integral_add' (hR.const_mul 2) hc, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add' hp hq, integral_const, integral_const, probReal_univ, one_smul, one_smul] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left (add_le_add hp' hq')
    (mul_nonneg ha.le (sq_nonneg g))]

end Six.Separate
