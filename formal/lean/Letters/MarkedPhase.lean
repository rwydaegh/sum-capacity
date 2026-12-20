import Letters.PhaseLimits
import Letters.GaussianRows
import Letters.ListLoss

/-! Reduction of the construction to the marked phase. The Gaussian phases
are explicit. The list cost and the power split are fixed functions of n.
It suffices to supply the three marked row identities, a bound on the loss
of conditional entropy, and the limit for the index information. -/
noncomputable section

namespace Letters.MarkedPhase
open Filter Real Price Comparison Scaling Sharp Separation PhaseLimits
open scoped Topology

def data (g : ℝ) (k : ℕ) (rows : ℕ → Rows) (n : ℕ) : Construction.Data :=
  ⟨n,Q k n,Separation.U g k n,V g (P k n),r k n,
    GaussianRows.base g (P k n) (Q k n),GaussianRows.rev g (P k n) (Q k n),rows n⟩

def e₁ (g : ℝ) (k n : ℕ) := ListLoss.cost k n (ListLoss.first g k n)
def e₂ (g : ℝ) (k n : ℕ) := ListLoss.cost k n (ListLoss.second g k n)

structure Identities (g : ℝ) (k n : ℕ) (y : Rows) (Δ I : ℝ) : Prop where
  valid : y.Valid
  S : y.S = log (B₁ g (P k n) (Q k n)) - e₁ g k n
  T : y.T = log (B₂ g (P k n) (Q k n)) - e₂ g k n + Δ
  D : y.D = log (1 + g * P k n) + Δ + I
  loss : 0 ≤ L g - Δ
  upper : L g - Δ ≤ A g * (1 + 4 / x k n) / w g k n

variable {g : ℝ} {k n : ℕ} {y : Rows} {Δ I : ℝ}

theorem z_eq (hg : 0 < g) (hn : 0 < n) (h : Identities g k n y Δ I) :
    y.z = (L g - V g (P k n)) - log (1 + g * Q k n / (1 + P k n)) +
      e₁ g k n - (L g - Δ) + I := by
  have hp : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  have he : log (1 + g * Q k n / (1 + P k n)) =
      log (B₁ g (P k n) (Q k n)) - log (1 + P k n) := by
    rw [← log_div (by unfold B₁; positivity) (by positivity)]
    congr 1
    unfold B₁
    field_simp
  rw [Rows.z,h.D,h.S,he,V,log_div (by positivity) (by positivity)]
  ring

theorem t_eq (hg : 0 < g) (hn : 0 < n) (h : Identities g k n y Δ I) :
    (GaussianRows.base g (P k n) (Q k n)).t - y.t =
      (L g - Δ) - (L g - V g (P k n)) + e₂ g k n - e₁ g k n := by
  have hp : 0 < P k n := by unfold P; positivity
  rw [Rows.t,Rows.t,GaussianRows.reference_T hg hp.le,GaussianRows.reference_S,h.T,h.S]
  ring

theorem B_eq (hg : 0 < g) (hn : 0 < n) (h : Identities g k n y Δ I) :
    (GaussianRows.base g (P k n) (Q k n)).B - y.B =
      e₁ g k n + e₂ g k n + (L g - Δ) - (L g - V g (P k n)) := by
  have hp : 0 < P k n := by unfold P; positivity
  rw [Rows.B,Rows.B,GaussianRows.reference_T hg hp.le,GaussianRows.reference_S,h.T,h.S]
  ring

def cap (g : ℝ) (k n : ℕ) := m₀ g * (1 + 4 / x k n) * (s k n ^ 2 / r k n)

theorem cap_limit (hk : 3 ≤ k) (g : ℝ) :
    Tendsto (cap g k) atTop (𝓝 (m₀ g * β k)) := by
  have hh := ((tendsto_const_nhds (x := (4:ℝ))).div_atTop (x_top hk)).const_add 1
  unfold cap
  simpa only [add_zero, mul_one] using (hh.const_mul (m₀ g)).mul (ratio_limit hk)

theorem cap_bound (hg : 0 < g) (hn : 0 < n) (hx : 0 < x k n)
    (h : Identities g k n y Δ I) :
    Q k n * (L g - Δ) / r k n ≤ cap g k n := by
  have hq : 0 < Q k n := by unfold Q; positivity
  have hr : 0 < r k n := by unfold r; positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.upper hq.le) hr.le).trans_eq ?_
  unfold w cap m₀
  rw [div_div_eq_mul_div]
  field_simp

variable {yₙ : ℕ → Rows} {δ i : ℕ → ℝ}

theorem unscale {u : ℕ → ℝ} {a : ℝ} (hk : 3 ≤ k)
    (h : Tendsto (fun n => Q k n * u n / r k n) atTop (𝓝 a)) :
    Tendsto (fun n => u n / r k n) atTop (𝓝 0) := by
  refine (h.div_atTop (q_top hk)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hq : 0 < Q k n := by unfold Q; positivity
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hq.ne']

theorem small_loss (hg : 0 < g) (hk : 3 ≤ k)
    (hh : ∀ᶠ n in atTop, Identities g k n (yₙ n) (δ n) (i n)) :
    Tendsto (fun n => (L g - δ n) / r k n) atTop (𝓝 0) := by
  have hu := (cap_limit hk g).div_atTop (q_top hk)
  have he := (x_top hk).eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hh,he] with n h hx
    exact div_nonneg h.loss (by unfold r; positivity)
  · filter_upwards [hh,he,eventually_gt_atTop 0] with n h hx hn
    have hq : 0 < Q k n := by unfold Q; positivity
    rw [le_div_iff₀ hq, mul_comm, ← mul_div_assoc]
    exact cap_bound hg hn hx h

theorem small_base (hg : 0 < g) (hk : 3 ≤ k) :
    Tendsto (fun n => (L g - V g (P k n)) / r k n) atTop (𝓝 0) := by
  apply unscale hk
  refine ((V_limit hg (p_top hk)).div_atTop (nr_top hk)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [pq hk, mul_assoc, mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]

theorem small_log (hk : 3 ≤ k) (g : ℝ) :
    Tendsto (fun n => log (1 + g * Q k n / (1 + P k n)) / r k n) atTop (𝓝 0) := by
  refine ((excess hk g one_pos).div_atTop (nr_top hk)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [one_mul, mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]

theorem inputs (hg : 0 < g) (hg1 : g < 1) (hk : 3 ≤ k)
    (hh : ∀ᶠ n in atTop, Identities g k n (yₙ n) (δ n) (i n))
    (hi : Tendsto (fun n => i n / r k n) atTop (𝓝 1)) :
    Construction.Inputs (data g k yₙ) (g⁻¹-g) (L g) (A g) (m₀ g) (β k) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < P k n ∧ 0 < Q k n ∧ 0 < x k n := by
    filter_upwards [eventually_gt_atTop 0, (x_top hk).eventually (eventually_gt_atTop 0)]
      with n hn hx
    exact ⟨hn,by unfold P; positivity,by unfold Q; positivity,hx⟩
  have h₁ := ListLoss.small_first hk hg
  have h₂ := ListLoss.small_second hk hg
  have hδ := small_loss hg hk hh
  have hV := small_base hg hk
  refine ⟨sub_pos.mpr (hg1.trans ((one_lt_inv₀ hg).mpr hg1)), L_pos hg hg1,
    tendsto_natCast_atTop_atTop, nr_top hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hh,hpos] with n h hp
    obtain ⟨_,hP,hQ,_⟩ := hp
    obtain ⟨hu,hv⟩ := GaussianRows.both_valid hg hg1 hP.le hQ.le
    exact ⟨hu,hv,h.valid,GaussianRows.reference_z _ _ _,GaussianRows.reference_B hg hP.le _,hQ⟩
  · refine (PhaseLimits.reference_t hg hk).congr' ?_
    filter_upwards [hpos] with n hp
    exact congrArg ((n:ℝ) * ·) (GaussianRows.reference_t hg hp.2.1.le hp.2.2.1.le).symm
  · refine (PhaseLimits.reversed_t hg hk).congr' ?_
    filter_upwards [hpos] with n hp
    exact (GaussianRows.reversed_t hg hp.2.1.le hp.2.2.1.le).symm
  · refine (PhaseLimits.reversed_z hg hk).congr' ?_
    filter_upwards [hpos] with n hp
    exact (GaussianRows.reversed_z hg hp.2.1.le hp.2.2.1.le).symm
  · have hl := ((((hV.sub (small_log hk g)).add (unscale hk h₁)).sub hδ).add hi)
    simp only [sub_zero,add_zero,zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [hh,hpos] with n h hp
    simp only [data,z_eq hg hp.1 h,add_div,sub_div,e₁]
  · have hl := ((hδ.sub hV).add (unscale hk h₂)).sub (unscale hk h₁)
    simp only [sub_zero,add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hh,hpos] with n h hp
    simp only [data,t_eq hg hp.1 h,add_div,sub_div,e₁,e₂]
  · refine (V_limit hg (p_top hk)).congr' ?_
    exact Filter.Eventually.of_forall fun n => by simp only [data, pq hk]
  · refine (reversed_cost hg hk).congr' ?_
    filter_upwards [hpos] with n hp
    simp only [data,GaussianRows.difference hg hp.2.1.le hp.2.2.1.le]
  · have hl := (h₁.add h₂).add (cap_limit hk g)
    rw [zero_add,zero_add] at hl
    refine ⟨_,hl,?_⟩
    filter_upwards [hh,hpos] with n h hp
    obtain ⟨hn,hp,hq,hx⟩ := hp
    have hr : 0 < r k n := by unfold r; positivity
    have hv := mul_nonneg hq.le (V_loss hg hg1 hp.le).1
    have hu := (div_le_iff₀ hr).mp (cap_bound hg hn hx h)
    simp only [data, B_eq hg hn h, e₁, e₂, mul_add, mul_div_cancel₀ _ hr.ne']
    linarith only [hv,hu]

end Letters.MarkedPhase
