import Letters.MACSeed
import Letters.MACChain
import Letters.ScheduleExact

/-! The common corner for the independent-auxiliary formulation. Each
state uses a pair of encoders with independent uniform private seeds.
The seven normalized ranks at each receiver are averaged before a
single rate split is chosen. -/

noncomputable section

namespace Letters

open MeasureTheory ProbabilityTheory

namespace MAC

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : Ω → MAC}

/-- Each rank is already in doubled nats per channel use. -/
def mean (μ : Measure Ω) (m : Ω → MAC) : MAC :=
  ⟨∫ z, (m z).u ∂μ, ∫ z, (m z).w ∂μ, ∫ z, (m z).v ∂μ,
    ∫ z, (m z).uw ∂μ, ∫ z, (m z).uv ∂μ, ∫ z, (m z).wv ∂μ, ∫ z, (m z).uwv ∂μ⟩

/-- Only the three subsets excluding the private seed are new. -/
structure ExtraMeasurable (μ : Measure Ω) (m : Ω → MAC) : Prop where
  w : AEMeasurable (fun z => (m z).w) μ
  v : AEMeasurable (fun z => (m z).v) μ
  wv : AEMeasurable (fun z => (m z).wv) μ

structure IntegrableRanks (μ : Measure Ω) (m : Ω → MAC) : Prop where
  u : Integrable (fun z => (m z).u) μ
  w : Integrable (fun z => (m z).w) μ
  v : Integrable (fun z => (m z).v) μ
  uw : Integrable (fun z => (m z).uw) μ
  uv : Integrable (fun z => (m z).uv) μ
  wv : Integrable (fun z => (m z).wv) μ
  uwv : Integrable (fun z => (m z).uwv) μ

/-- The order private, private plus opposite common, all, together
with the four chain inequalities, bounds the extra ranks below too. -/
structure Ordered (m : MAC) : Prop where
  chain : m.ChainBounds
  subset : m.u ≤ m.uv
  total : m.uv ≤ m.uwv
  w : m.w ≤ m.uwv
  v : m.v ≤ m.uwv
  wv : m.wv ≤ m.uwv

private theorem dominated {f g : Ω → ℝ} (hg : Integrable g μ) (hf : AEMeasurable f μ)
    (h : ∀ᵐ z ∂μ, 0 ≤ f z ∧ f z ≤ g z) : Integrable f μ := by
  refine hg.mono' hf.aestronglyMeasurable ?_
  filter_upwards [h] with z hz
  rw [Real.norm_of_nonneg hz.1]
  exact hz.2

theorem ExtraMeasurable.integrable (hm : ExtraMeasurable μ m)
    (hu : Integrable (fun z => (m z).u) μ) (huw : Integrable (fun z => (m z).uw) μ)
    (huv : Integrable (fun z => (m z).uv) μ) (hd : Integrable (fun z => (m z).uwv) μ)
    (h : ∀ᵐ z ∂μ, (m z).Ordered) : IntegrableRanks μ m := by
  refine ⟨hu, dominated hd hm.w ?_, dominated hd hm.v ?_, huw, huv, dominated hd hm.wv ?_, hd⟩
  · filter_upwards [h] with z hz
    exact ⟨by linarith only [hz.total, hz.chain.w_uv], hz.w⟩
  · filter_upwards [h] with z hz
    exact ⟨by linarith only [hz.subset, hz.chain.v_u], hz.v⟩
  · filter_upwards [h] with z hz
    exact ⟨by linarith only [hz.subset, hz.total, hz.chain.wv_u], hz.wv⟩

/-- Integrate all four inequalities against the same law of public
states. Its weights are channel-use shares. -/
theorem IntegrableRanks.mean_chain (hm : IntegrableRanks μ m)
    (h : ∀ᵐ z ∂μ, (m z).ChainBounds) : (mean μ m).ChainBounds := by
  constructor
  · have hh := integral_mono_ae hm.uwv (hm.w.fun_add hm.uv) (h.mono fun _ hz => hz.w_uv)
    rw [integral_add hm.w hm.uv] at hh
    exact hh
  · have hh := integral_mono_ae hm.uv (hm.v.fun_add hm.u) (h.mono fun _ hz => hz.v_u)
    rw [integral_add hm.v hm.u] at hh
    exact hh
  · have hh := integral_mono_ae (hm.uwv.fun_add hm.u) (hm.uw.fun_add hm.uv)
      (h.mono fun _ hz => hz.uw_uv)
    rw [integral_add hm.uwv hm.u, integral_add hm.uw hm.uv] at hh
    exact hh
  · have hh := integral_mono_ae hm.uwv (hm.wv.fun_add hm.u) (h.mono fun _ hz => hz.wv_u)
    rw [integral_add hm.wv hm.u] at hh
    exact hh

end MAC

namespace Channel

open Averaging

variable {n d : ℕ} {a b p q : ℝ} {x : Rows} {m k : MAC} {s : Scheme.{0}}

/-- Keep the seed explicit, because each extra rank uses that particular
random variable in its complementary observations. -/
def Input.SeedFor (x : Input n) (U : x.Ω → unitInterval) : Prop :=
  Measurable U ∧ IndepFun U x.label x.μ ∧ x.μ.map U = volume ∧
    ∃ f : x.W × unitInterval → Space n, Measurable f ∧ ∀ z, x.X z = f (x.label z, U z)

/-- The same pair of encoders realizes the state powers, all eight
rows, and the two sets of seven subset bounds. The user spaces are
independent through the product law in the definition of the ranks. -/
def MACState (a b : ℝ) (d : ℕ) (p q : ℝ) (r : Rows) (m k : MAC) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ d ∧ ∃ x y : Input n, ∃ U : x.Ω → unitInterval,
    ∃ V : y.Ω → unitInterval, x.SeedFor U ∧ y.SeedFor V ∧
      p = x.power ∧ q = y.power ∧ r = rows a b x y ∧
      m = mac a x y U ∧ k = mac b y x V

theorem mac_state (a b : ℝ) (hn : 0 < n) (hd : n ≤ d) (x y : Input n) :
    ∃ m k : MAC, MACState a b d x.power y.power (rows a b x y) m k := by
  obtain ⟨U, hU⟩ := x.withSeed_seeded
  obtain ⟨V, hV⟩ := y.withSeed_seeded
  exact ⟨_, _, n, hn, hd, x.withSeed, y.withSeed, U, V, hU, hV,
    x.withSeed_power.symm, y.withSeed_power.symm, (rows_withSeed a b x y).symm, rfl, rfl⟩

theorem MACState.rows_eq (h : MACState a b d p q x m k) : x = m.rows k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩ := h
  rfl

theorem Input.SeedFor.ordered (a : ℝ) {x : Input n} (y : Input n) {U : x.Ω → unitInterval}
    (h : x.SeedFor U) : (mac a x y U).Ordered := by
  obtain ⟨hm, hi, _, f, hf, he⟩ := h
  obtain ⟨hw, hv, hwv⟩ := mac_upper a x y hm
  obtain ⟨hac, hcd, _⟩ := row_bounds a x y
  exact ⟨mac_chain a x y hm hi (f := f) hf he, hac, hcd, hw, hv, hwv⟩

theorem MACState.ordered (h : MACState a b d p q x m k) : m.Ordered ∧ k.Ordered := by
  obtain ⟨_, _, _, x, y, _, _, hU, hV, _, _, _, rfl, rfl⟩ := h
  exact ⟨hU.ordered a y, hV.ordered b x⟩

/-- Statewise existence by itself makes no measurable selection claim. -/
theorem mac_states (hs : s ∈ laws a b d) :
    ∀ᵐ z ∂s.μ, ∃ m k : MAC, MACState a b d (s.p z) (s.q z) (s.x z) m k := by
  simp only [laws, Set.mem_ofPred_eq] at hs
  filter_upwards [hs] with z hz
  obtain ⟨n, hn, hd, x, y, he, hp, hq⟩ := hz
  rw [hp, hq, he]
  exact mac_state a b hn hd x y

/-- Measurability is required only for the three additional ranks at
each receiver. The other four per receiver are part of the scheme. -/
structure MACSchedule (a b : ℝ) (d : ℕ) (s : Scheme.{0}) where
  left : s.Ω → MAC
  right : s.Ω → MAC
  actual : ∀ᵐ z ∂s.μ, MACState a b d (s.p z) (s.q z) (s.x z) (left z) (right z)
  meas_left : MAC.ExtraMeasurable s.μ left
  meas_right : MAC.ExtraMeasurable s.μ right

namespace MACSchedule

variable (M : MACSchedule a b d s)

theorem mem (M : MACSchedule a b d s) : s ∈ laws a b d := by
  simp only [laws, Set.mem_ofPred_eq]
  filter_upwards [M.actual] with z hz
  obtain ⟨n, hn, hd, x, y, _, _, _, _, hp, hq, he, _, _⟩ := hz
  exact ⟨n, hn, hd, x, y, he, hp, hq⟩

theorem rows_ae : ∀ᵐ z ∂s.μ, s.x z = (M.left z).rows (M.right z) :=
  M.actual.mono fun _ hz => hz.rows_eq

theorem mean_rows :
    average s = (MAC.mean s.μ M.left).rows (MAC.mean s.μ M.right) := by
  unfold Averaging.average MAC.mean MAC.rows
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [M.rows_ae] with z hz <;> rw [hz] <;> rfl

theorem ordered : ∀ᵐ z ∂s.μ, (M.left z).Ordered ∧ (M.right z).Ordered :=
  M.actual.mono fun _ hz => hz.ordered

theorem integrable : MAC.IntegrableRanks s.μ M.left ∧ MAC.IntegrableRanks s.μ M.right := by
  exact ⟨M.meas_left.integrable
      (s.int_a₁.congr (M.rows_ae.mono fun _ hz => congrArg Rows.a₁ hz))
      (s.int_b₁.congr (M.rows_ae.mono fun _ hz => congrArg Rows.b₁ hz))
      (s.int_c₁.congr (M.rows_ae.mono fun _ hz => congrArg Rows.c₁ hz))
      (s.int_d₁.congr (M.rows_ae.mono fun _ hz => congrArg Rows.d₁ hz))
      (M.ordered.mono fun _ hz => hz.1),
    M.meas_right.integrable
      (s.int_a₂.congr (M.rows_ae.mono fun _ hz => congrArg Rows.a₂ hz))
      (s.int_b₂.congr (M.rows_ae.mono fun _ hz => congrArg Rows.b₂ hz))
      (s.int_c₂.congr (M.rows_ae.mono fun _ hz => congrArg Rows.c₂ hz))
      (s.int_d₂.congr (M.rows_ae.mono fun _ hz => congrArg Rows.d₂ hz))
      (M.ordered.mono fun _ hz => hz.2)⟩

theorem mean_chain :
    (MAC.mean s.μ M.left).ChainBounds ∧ (MAC.mean s.μ M.right).ChainBounds :=
  ⟨M.integrable.1.mean_chain (M.ordered.mono fun _ hz => hz.1.chain),
    M.integrable.2.mean_chain (M.ordered.mono fun _ hz => hz.2.chain)⟩

/-- Both receivers use the same split. The three equalities of sum
bounds need hold only after averaging. -/
theorem common_corner (hST : (average s).S = (average s).T)
    (hTD : (average s).T = (average s).D) :
    ∃ r : Rates, (average s).Allows r ∧ r.sum = ((average s).S + (average s).T) / 4 ∧
      (MAC.mean s.μ M.left).Allows r.s₁ r.t₁ r.t₂ ∧
      (MAC.mean s.μ M.right).Allows r.s₂ r.t₂ r.t₁ := by
  have h := average_valid a b M.mem
  rw [M.mean_rows] at h hST hTD ⊢
  exact MAC.common_corner M.mean_chain.1 M.mean_chain.2 h.a₁_nonneg h.a₂_nonneg
    h.a₁_le_c₁ h.a₂_le_c₂ h.c₁_le_d₁ h.c₂_le_d₂ hST hTD

theorem sum_bounds {r : Rates} (hl : (MAC.mean s.μ M.left).Allows r.s₁ r.t₁ r.t₂)
    (hr : (MAC.mean s.μ M.right).Allows r.s₂ r.t₂ r.t₁) :
    2 * r.sum ≤ (average s).S ∧ 2 * r.sum ≤ (average s).T ∧ 2 * r.sum ≤ (average s).D := by
  rw [M.mean_rows]
  exact MAC.sum_bounds hl hr le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl

end MACSchedule

/-- On countable schedules the extra ranks may be chosen as functions
of the ten public coordinates. Even when singleton states are not
measurable, the range of this tuple is a countable standard Borel space. -/
private theorem measurable_record [Countable s.Ω] (g : ℝ → ℝ → Rows → ℝ) :
    AEMeasurable (fun z => g (s.p z) (s.q z) (s.x z)) s.μ := by
  let key : s.Ω → Fin 10 → ℝ := fun z =>
    ![s.p z, s.q z, (s.x z).a₁, (s.x z).b₁, (s.x z).c₁, (s.x z).d₁,
      (s.x z).a₂, (s.x z).b₂, (s.x z).c₂, (s.x z).d₂]
  have hk : AEMeasurable key s.μ := by
    refine aemeasurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact s.int_p.aemeasurable
    · exact s.int_q.aemeasurable
    · exact s.int_a₁.aemeasurable
    · exact s.int_b₁.aemeasurable
    · exact s.int_c₁.aemeasurable
    · exact s.int_d₁.aemeasurable
    · exact s.int_a₂.aemeasurable
    · exact s.int_b₂.aemeasurable
    · exact s.int_c₂.aemeasurable
    · exact s.int_d₂.aemeasurable
  let : Countable (Set.range key) := (Set.countable_range key).to_subtype
  let f : Set.range key → ℝ := fun z =>
    g (z.val 0) (z.val 1) ⟨z.val 2, z.val 3, z.val 4, z.val 5, z.val 6, z.val 7, z.val 8, z.val 9⟩
  exact (measurable_of_countable f).comp_aemeasurable
    (hk.subtype_mk (hfs := fun z => Set.mem_range_self (f := key) z))

private theorem extra_of_countable [Countable s.Ω] (g : ℝ → ℝ → Rows → MAC) :
    MAC.ExtraMeasurable s.μ (fun z => g (s.p z) (s.q z) (s.x z)) :=
  ⟨measurable_record (s := s) (fun p q r => (g p q r).w),
   measurable_record (s := s) (fun p q r => (g p q r).v),
   measurable_record (s := s) (fun p q r => (g p q r).wv)⟩

theorem mac_schedule_countable [Countable s.Ω] (hs : s ∈ laws a b d) :
    Nonempty (MACSchedule a b d s) := by
  classical
  have hex (p q : ℝ) (r : Rows) : ∃ m k : MAC,
      (∃ i j : MAC, MACState a b d p q r i j) → MACState a b d p q r m k := by
    by_cases h : ∃ i j : MAC, MACState a b d p q r i j
    · obtain ⟨i, j, hij⟩ := h
      exact ⟨i, j, fun _ => hij⟩
    · let zero : MAC := ⟨0, 0, 0, 0, 0, 0, 0⟩
      exact ⟨zero, zero, fun h' => (h h').elim⟩
  choose L R h using hex
  exact ⟨⟨(fun z => L (s.p z) (s.q z) (s.x z)), (fun z => R (s.p z) (s.q z) (s.x z)),
    (mac_states hs).mono fun _ hz => h _ _ _ hz, extra_of_countable L, extra_of_countable R⟩⟩

theorem mac_corner_finite [Finite s.Ω] (hs : s ∈ laws a b d)
    (hST : (average s).S = (average s).T) (hTD : (average s).T = (average s).D) :
    ∃ (M : MACSchedule a b d s) (r : Rates),
      (average s).Allows r ∧ r.sum = ((average s).S + (average s).T) / 4 ∧
      (MAC.mean s.μ M.left).Allows r.s₁ r.t₁ r.t₂ ∧
      (MAC.mean s.μ M.right).Allows r.s₂ r.t₂ r.t₁ := by
  obtain ⟨M⟩ := mac_schedule_countable hs
  exact ⟨M, M.common_corner hST hTD⟩

/-- Realize a schedule with at most eleven public states. The two
powers and all eight averaged rows are exact. Each selected state,
even pointwise, has a deterministic pair of seeded encoders. -/
theorem mac_finite_representation (hs : s ∈ laws a b d) :
    ∃ t ∈ laws a b d, Finite t.Ω ∧ MeasurableSingletonClass t.Ω ∧ Nat.card t.Ω ≤ 11 ∧
      average t = average s ∧ (∫ i, t.p i ∂t.μ) = (∫ z, s.p z ∂s.μ) ∧
      (∫ i, t.q i ∂t.μ) = (∫ z, s.q z ∂s.μ) ∧
      ∃ M : MACSchedule a b d t,
        ∀ i, MACState a b d (t.p i) (t.q i) (t.x i) (M.left i) (M.right i) := by
  let G := {z : s.Ω | ∃ m k : MAC, MACState a b d (s.p z) (s.q z) (s.x z) m k}
  obtain ⟨t, hfin, hsingle, hcard, hsample, ha, hp, hq⟩ :=
    ScheduleExact.finite_representation s (G := G) (mac_states hs)
  have he (i : t.Ω) : ∃ m k : MAC, MACState a b d (t.p i) (t.q i) (t.x i) m k := by
    obtain ⟨z, hz, hx, hp', hq'⟩ := hsample i
    rw [hp', hq', hx]
    exact hz
  choose L R h using he
  have hm (f : t.Ω → MAC) : MAC.ExtraMeasurable t.μ f :=
    ⟨(measurable_of_countable _).aemeasurable, (measurable_of_countable _).aemeasurable,
      (measurable_of_countable _).aemeasurable⟩
  let M : MACSchedule a b d t := ⟨L, R, ae_of_all _ h, hm L, hm R⟩
  exact ⟨t, M.mem, hfin, hsingle, hcard, ha, hp, hq, M, h⟩

/-- At the common corner there is an exact finite public schedule of
independent-seed laws and a single nonnegative split meeting all fourteen
averaged subset constraints. No selection hypothesis on the initial
schedule, nor any slack in the power budgets, is needed. -/
theorem mac_common_corner (hs : s ∈ laws a b d)
    (hST : (average s).S = (average s).T) (hTD : (average s).T = (average s).D) :
    ∃ t ∈ laws a b d, Finite t.Ω ∧ MeasurableSingletonClass t.Ω ∧ Nat.card t.Ω ≤ 11 ∧
      average t = average s ∧ (∫ i, t.p i ∂t.μ) = (∫ z, s.p z ∂s.μ) ∧
      (∫ i, t.q i ∂t.μ) = (∫ z, s.q z ∂s.μ) ∧
      ∃ (M : MACSchedule a b d t) (r : Rates),
        (∀ i, MACState a b d (t.p i) (t.q i) (t.x i) (M.left i) (M.right i)) ∧
        (average s).Allows r ∧ r.sum = ((average s).S + (average s).T) / 4 ∧
        (MAC.mean t.μ M.left).Allows r.s₁ r.t₁ r.t₂ ∧
        (MAC.mean t.μ M.right).Allows r.s₂ r.t₂ r.t₁ := by
  obtain ⟨t, ht, hfin, hsingle, hcard, ha, hp, hq, M, he⟩ := mac_finite_representation hs
  obtain ⟨r, hr⟩ := M.common_corner (by rwa [ha]) (by rwa [ha])
  rw [ha] at hr
  exact ⟨t, ht, hfin, hsingle, hcard, ha, hp, hq, M, r, he, hr⟩

end Channel

end Letters
