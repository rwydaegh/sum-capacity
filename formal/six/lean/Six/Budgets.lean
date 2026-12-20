import Six.Basic

/-! Time sharing with different budgets. The operational sum capacity
is concave in the two powers. At a fixed positive total, time division
is optimal at an interior split exactly when it is optimal at the
equal split. -/

noncomputable section

namespace Six.Budgets

open Letters Letters.Channel Letters.Averaging Letters.Phases MeasureTheory Real

/-- Track the power integrals as two observables on the same state
space. This permits the use of the public three-way averaging identity. -/
private def observables (s : Scheme.{0}) : Scheme.{0} :=
  { s with
    x := fun z => { s.x z with a₁ := s.p z, a₂ := s.q z }
    int_a₁ := s.int_p
    int_a₂ := s.int_q }

theorem feasible_mix {θ v : ℝ} (h : Shares θ v) {s t u : Scheme.{0}}
    {P Q P' Q' P'' Q'' : ℝ} (hs : Feasible s P Q) (ht : Feasible t P' Q')
    (hu : Feasible u P'' Q'') :
    Feasible (h.scheme s t u) (mix θ v P P' P'') (mix θ v Q Q' Q'') := by
  have he := h.average_eq (observables s) (observables t) (observables u)
  have h₁ := (congrArg Rows.a₁ he).trans_le (h.mono hs.1 ht.1 hu.1)
  have h₂ := (congrArg Rows.a₂ he).trans_le (h.mono hs.2 ht.2 hu.2)
  refine ⟨le_trans (le_of_eq ?_) h₁, le_trans (le_of_eq ?_) h₂⟩
  all_goals
    simp only [Averaging.average, Shares.scheme]
    congr 1
    funext z
    rcases z with z | (z | z) <;> rfl

section Interpolation

variable {a b c d P Q P' Q' : ℝ}

private def combine (c d : ℝ) (r s : Rates) : Rates :=
  ⟨c * r.s₁ + d * s.s₁, c * r.t₁ + d * s.t₁,
   c * r.s₂ + d * s.s₂, c * r.t₂ + d * s.t₂⟩

private theorem combine_pair (c d : ℝ) (r s : Rates) :
    (combine c d r s).pair = c • r.pair + d • s.pair := by
  ext <;> simp only [combine, Rates.pair, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

private theorem combine_allows {x y : Rows} {r s : Rates} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d = 1) (hr : x.Allows r) (hs : y.Allows s) :
    (Rows.blend d 0 x y y).Allows (combine c d r s) := by
  have hm {i j k l : ℝ} (hi : i ≤ j) (hk : k ≤ l) : c * i + d * k ≤ c * j + d * l :=
    add_le_add (mul_le_mul_of_nonneg_left hi hc) (mul_le_mul_of_nonneg_left hk hd)
  have he : 1 - d = c := by linarith
  have nn {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) : 0 ≤ c * i + d * j :=
    add_nonneg (mul_nonneg hc hi) (mul_nonneg hd hj)
  refine ⟨⟨nn hr.nonneg.s₁ hs.nonneg.s₁, nn hr.nonneg.t₁ hs.nonneg.t₁,
    nn hr.nonneg.s₂ hs.nonneg.s₂, nn hr.nonneg.t₂ hs.nonneg.t₂⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Rows.blend, mix, zero_mul, add_zero, one_mul, he, combine]
  · exact hm hr.a₁ hs.a₁
  · linarith only [hm hr.b₁ hs.b₁]
  · linarith only [hm hr.c₁ hs.c₁]
  · linarith only [hm hr.d₁ hs.d₁]
  · exact hm hr.a₂ hs.a₂
  · linarith only [hm hr.b₂ hs.b₂]
  · linarith only [hm hr.c₂ hs.c₂]
  · linarith only [hm hr.d₂ hs.d₂]

private theorem laws_mono {m n : ℕ} (hmn : m ≤ n) : laws a b m ⊆ laws a b n := by
  intro s hs
  simp only [laws, Set.mem_ofPred_eq] at hs ⊢
  filter_upwards [hs] with z hz
  obtain ⟨k, hk, hkm, h⟩ := hz
  exact ⟨k, hk, hkm.trans hmn, h⟩

/-- A convex combination of two letter schemes works at the same
combination of their budgets. The length bound is the larger of the two. -/
theorem letters_mix (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1)
    {x y : ℝ × ℝ} (hx : x ∈ Operational.letters a b P Q)
    (hy : y ∈ Operational.letters a b P' Q') :
    c • x + d • y ∈ Operational.letters a b (c * P + d * P') (c * Q + d * Q') := by
  obtain ⟨m, s, hs, hps, r, hr, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, t, ht, hpt, r', hr', rfl⟩ := Set.mem_iUnion.mp hy
  have hw : Shares d 0 := ⟨by linarith, hd, by simp⟩
  have hl := laws_mono (le_max_left m n) hs
  have hu := laws_mono (le_max_right m n) ht
  have hf := feasible_mix hw hps hpt hpt
  simp only [mix, zero_mul, add_zero, one_mul, show 1 - d = c by linarith] at hf
  refine Set.mem_iUnion.mpr ⟨max m n, _, hw.mem hl hu hu, hf, combine c d r r', ?_,
    combine_pair ..⟩
  rw [hw.average_eq]
  exact combine_allows hc hd hcd hr hr'

/-- The output budgets must be positive for the coding theorem.
The endpoint schemes themselves can have silent senders. -/
theorem region_mix (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1)
    (hp : 0 < c * P + d * P') (hq : 0 < c * Q + d * Q')
    {x y : ℝ × ℝ} (hx : x ∈ Operational.region a b P Q)
    (hy : y ∈ Operational.region a b P' Q') :
    c • x + d • y ∈ Operational.region a b (c * P + d * P') (c * Q + d * Q') := by
  rw [Operational.region_equality a b (fun k _ => Operational.forward a b hp hq k)]
  exact map_mem_closure₂' (f := fun z w : ℝ × ℝ => c • z + d • w)
    (fun _ => by fun_prop) (fun _ => by fun_prop)
    (Operational.converse_region a b hx) (Operational.converse_region a b hy)
    (fun _ hz _ hw => letters_mix hc hd hcd hz hw)

/-- Operational sum capacity is jointly concave wherever the mixed
budgets are both positive. The two signed gains need not be equal. -/
theorem capacity_mix (a b : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hP' : 0 ≤ P') (hQ' : 0 ≤ Q')
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1)
    (hp : 0 < c * P + d * P') (hq : 0 < c * Q + d * Q') :
    c * Operational.sumCapacity a b P Q + d * Operational.sumCapacity a b P' Q' ≤
      Operational.sumCapacity a b (c * P + d * P') (c * Q + d * Q') := by
  have hsup {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
      Operational.sumCapacity a b p q ∈
        closure ((fun z : ℝ × ℝ => z.1 + z.2) '' Operational.region a b p q) :=
    csSup_mem_closure ⟨_, _, Operational.zero_mem a b hp hq, rfl⟩ (Operational.bddAbove a b)
  let C := Operational.sumCapacity a b (c * P + d * P') (c * Q + d * Q')
  change _ ∈ Set.Iic C
  rw [← isClosed_Iic.closure_eq]
  refine map_mem_closure₂' (f := fun z w : ℝ => c * z + d * w)
    (fun _ => by fun_prop) (fun _ => by fun_prop) (hsup hP hQ) (hsup hP' hQ') ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  have h := Operational.le_sumCapacity a b (region_mix hc hd hcd hp hq hz hw)
  change c * (z.1 + z.2) + d * (w.1 + w.2) ≤ C
  change c * z.1 + d * w.1 + (c * z.2 + d * w.2) ≤ C at h
  linarith only [h]

end Interpolation

section Division

variable {P Q T : ℝ}

/-- The entire closed budget segment is available for concavity. A
strict mixture of distinct endpoints has two positive budgets, so it
is enough to apply the operational coding theorem there. -/
theorem concave_split (a b T : ℝ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) T) (fun p => Operational.sumCapacity a b p (T - p)) := by
  refine concaveOn_iff_pairwise_pos.mpr ⟨convex_Icc _ _, ?_⟩
  intro p hp q hq hne c d hc hd hcd
  have pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) : 0 < c * x + d * y := by
    rcases hx.eq_or_lt with he | he
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le hx)
        (mul_pos hd (hy.lt_of_ne (by rwa [he])))
    · exact add_pos_of_pos_of_nonneg (mul_pos hc he) (mul_nonneg hd.le hy)
  have hp' := sub_nonneg.mpr hp.2
  have hq' := sub_nonneg.mpr hq.2
  have h := capacity_mix a b hp.1 hp' hq.1 hq' hc.le hd.le hcd
    (pos hp.1 hq.1 hne) (pos hp' hq' (by exact fun he => hne (sub_right_injective he)))
  rw [show c * (T - p) + d * (T - q) = T - (c * p + d * q) by
    linear_combination T * hcd] at h
  exact h

/-- A private Gaussian letter. This also covers a silent sender. -/
theorem private_letters (a b : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    ((GaussianRows.f (a ^ 2) P Q - GaussianRows.f (a ^ 2) 0 Q) / 2,
      (GaussianRows.f (b ^ 2) Q P - GaussianRows.f (b ^ 2) 0 P) / 2) ∈
      Operational.letters a b P Q := by
  let x := GaussianInputs.input 1 hp le_rfl
  let y := GaussianInputs.input 1 hq le_rfl
  let r := GaussianRows.f (a ^ 2) P Q - GaussianRows.f (a ^ 2) 0 Q
  let s := GaussianRows.f (b ^ 2) Q P - GaussianRows.f (b ^ 2) 0 P
  have hr (i j : Bool) : row a x y i j = r := by
    simpa only [ite_self] using GaussianInputs.row_eq Nat.one_pos
      (rfl : a ^ 2 = a ^ 2) hp le_rfl hq le_rfl i j
  have hs (i j : Bool) : row b y x i j = s := by
    simpa only [ite_self] using GaussianInputs.row_eq Nat.one_pos
      (rfl : b ^ 2 = b ^ 2) hq le_rfl hp le_rfl i j
  have hr0 := (row_nonneg a x y true true).trans_eq (hr true true)
  have hs0 := (row_nonneg b y x true true).trans_eq (hs true true)
  refine Set.mem_iUnion.mpr ⟨1, _, single_mem a b x y Nat.one_pos le_rfl,
    (single_feasible ..).mpr ⟨(GaussianInputs.power Nat.one_pos hp le_rfl).le,
      (GaussianInputs.power Nat.one_pos hq le_rfl).le⟩,
    ⟨r, 0, s, 0⟩, ?_, ?_⟩
  · rw [single_average]
    refine ⟨⟨hr0, le_rfl, hs0, le_rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [rows, add_zero, hr, hs, le_refl]
  · simp only [Rates.pair, add_zero, r, s]

/-- At powers P and Q, allocate each sender its own fraction of the
time and let it transmit at power P + Q when active. -/
theorem division_achievable (a b : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    (P / (P + Q) * (log (1 + (P + Q)) / 2), Q / (P + Q) * (log (1 + (P + Q)) / 2)) ∈
      Operational.region a b P Q := by
  have ht := add_pos hp hq
  have h₁ := private_letters a b ht.le (le_refl 0)
  have h₂ := private_letters a b (le_refl 0) ht.le
  simp only [GaussianRows.f, mul_zero, add_zero, log_one, sub_self, sub_zero, zero_div] at h₁ h₂
  have hw : P / (P + Q) + Q / (P + Q) = 1 := by rw [← add_div, div_self ht.ne']
  have h := letters_mix (div_pos hp ht).le (div_pos hq ht).le hw h₁ h₂
  simp only [mul_zero, add_zero, zero_add, div_mul_cancel₀ _ ht.ne', Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul] at h
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
  exact Operational.forward a b hp hq d hd

theorem division_le (a b : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    log (1 + (P + Q)) / 2 ≤ Operational.sumCapacity a b P Q := by
  have h := Operational.le_sumCapacity a b (division_achievable a b hp hq)
  dsimp only at h
  rwa [← add_mul, ← add_div, div_self (add_pos hp hq).ne', one_mul] at h

end Division

section Criterion

variable {P Q T : ℝ}

/-- The gain over time division is concave, including at the endpoints. -/
theorem gain_concave (a b T : ℝ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) T)
      (fun p => Operational.sumCapacity a b p (T - p) - log (1 + T) / 2) :=
  (concave_split a b T).sub (convexOn_const _ (convex_Icc _ _))

/-- If a concave function vanishes at an interior minimum, it vanishes
throughout the interior. No endpoint values are needed. -/
private theorem interior_zero {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) T) f)
    (hn : ∀ p ∈ Set.Ioo 0 T, 0 ≤ f p) {x y : ℝ} (hx : x ∈ Set.Ioo 0 T)
    (hy : y ∈ Set.Ioo 0 T) (h : f x = 0) : f y = 0 := by
  refine le_antisymm ?_ (hn y hy)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨z, hz, hzx⟩ := exists_between hx.1
    have hz' : z ∈ Set.Ioo 0 T := ⟨hz, hzx.trans hx.2⟩
    exact (hf.right_le_of_le_left (Set.Ioo_subset_Icc_self hz') (Set.Ioo_subset_Icc_self hy)
      (Ioo_subset_openSegment ⟨hzx, hxy⟩) (h.trans_le (hn z hz'))).trans_eq h
  · exact h.le
  · obtain ⟨z, hxz, hz⟩ := exists_between hx.2
    have hz' : z ∈ Set.Ioo 0 T := ⟨hx.1.trans hxz, hz⟩
    exact (hf.left_le_of_le_right (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hz')
      (Ioo_subset_openSegment ⟨hyx, hxz⟩) (h.trans_le (hn z hz'))).trans_eq h

/-- At fixed total power the criterion is identical at any two positive
splits. The two gains need not have the same size or sign. -/
theorem division_iff_split (a b : ℝ) {x y : ℝ} (hx : x ∈ Set.Ioo 0 T)
    (hy : y ∈ Set.Ioo 0 T) :
    Operational.sumCapacity a b x (T - x) = log (1 + T) / 2 ↔
      Operational.sumCapacity a b y (T - y) = log (1 + T) / 2 := by
  have hn (p : ℝ) (hp : p ∈ Set.Ioo 0 T) :
      0 ≤ Operational.sumCapacity a b p (T - p) - log (1 + T) / 2 := by
    have hl := division_le a b hp.1 (sub_pos.mpr hp.2)
    rw [add_sub_cancel] at hl
    exact sub_nonneg.mpr hl
  exact sub_eq_zero.symm.trans (Iff.trans
    ⟨interior_zero (gain_concave a b T) hn hx hy, interior_zero (gain_concave a b T) hn hy hx⟩
    sub_eq_zero)

/-- To decide whether time division achieves sum capacity with positive
budgets it suffices to test the equal split at the same total power. -/
theorem division_iff_equal (a b : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    Operational.sumCapacity a b P Q = log (1 + (P + Q)) / 2 ↔
      Operational.sumCapacity a b ((P + Q) / 2) ((P + Q) / 2) = division ((P + Q) / 2) := by
  have h := division_iff_split a b (show P ∈ Set.Ioo 0 (P + Q) from ⟨hp, by linarith⟩)
    (show (P + Q) / 2 ∈ Set.Ioo 0 (P + Q) from ⟨by linarith, by linarith⟩)
  rw [add_sub_cancel_left, show P + Q - (P + Q) / 2 = (P + Q) / 2 by ring] at h
  rwa [division, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Strict improvement over time division is likewise independent of
the positive split. -/
theorem beats_division_iff_equal (a b : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    log (1 + (P + Q)) / 2 < Operational.sumCapacity a b P Q ↔
      division ((P + Q) / 2) < Operational.sumCapacity a b ((P + Q) / 2) ((P + Q) / 2) := by
  have hm := half_pos (add_pos hp hq)
  have he : division ((P + Q) / 2) ≤
      Operational.sumCapacity a b ((P + Q) / 2) ((P + Q) / 2) := by
    rw [division, two_mul]
    exact division_le a b hm hm
  rw [(division_le a b hp hq).lt_iff_ne, he.lt_iff_ne]
  exact ne_comm.trans ((not_congr (division_iff_equal a b hp hq)).trans ne_comm)

end Criterion

section Schedules

/-- A time-division power schedule. At most one sender is active at
almost every time. The powers may vary, and idle time is allowed. -/
structure Turns (P Q : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  x : Ω → ℝ
  y : Ω → ℝ
  valid : ∀ᵐ w ∂μ, 0 ≤ x w ∧ 0 ≤ y w ∧ (x w = 0 ∨ y w = 0)
  ix : Integrable x μ
  iy : Integrable y μ
  px : (∫ w, x w ∂μ) ≤ P
  py : (∫ w, y w ∂μ) ≤ Q

attribute [instance] Turns.space Turns.prob

variable {P Q : ℝ}

/-- The two AWGN rates in ordinary nats per channel use. -/
def Turns.pair (s : Turns P Q) : ℝ × ℝ :=
  ((∫ w, log (1 + s.x w) ∂s.μ) / 2, (∫ w, log (1 + s.y w) ∂s.μ) / 2)

private theorem log_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → ℝ} (hi : Integrable x μ) (hx : ∀ᵐ w ∂μ, 0 ≤ x w) :
    Integrable (fun w => log (1 + x w)) μ := by
  refine hi.mono' ((aemeasurable_const.add hi.aemeasurable).log.aestronglyMeasurable) ?_
  filter_upwards [hx] with w hw
  rw [Real.norm_of_nonneg (log_nonneg (by linarith : 1 ≤ 1 + x w))]
  exact (log_le_sub_one_of_pos (by linarith : 0 < 1 + x w)).trans_eq (by ring)

/-- No time-division schedule, including one with a continuum of
active powers, can improve on constant total power. -/
theorem Turns.upper (s : Turns P Q) : s.pair.1 + s.pair.2 ≤ log (1 + (P + Q)) / 2 := by
  have hx : ∀ᵐ w ∂s.μ, 0 ≤ s.x w := s.valid.mono fun _ h => h.1
  have hy : ∀ᵐ w ∂s.μ, 0 ≤ s.y w := s.valid.mono fun _ h => h.2.1
  let z := fun w => s.x w + s.y w
  have hi : Integrable z s.μ := s.ix.fun_add s.iy
  have hz : ∀ᵐ w ∂s.μ, 0 ≤ z w := s.valid.mono fun _ h => add_nonneg h.1 h.2.1
  have hsum : (∫ w, z w ∂s.μ) ≤ P + Q := by
    rw [show z = (fun w => s.x w + s.y w) from rfl, integral_add s.ix s.iy]
    exact add_le_add s.px s.py
  have hpos : 0 < 1 + (∫ w, z w ∂s.μ) :=
    add_pos_of_pos_of_nonneg one_pos (integral_nonneg_of_ae hz)
  have he : (∫ w, log (1 + s.x w) + log (1 + s.y w) ∂s.μ) =
      ∫ w, log (1 + z w) ∂s.μ := by
    apply integral_congr_ae
    filter_upwards [s.valid] with w hw
    rcases hw.2.2 with h | h <;> simp [z, h]
  have hc : ConcaveOn ℝ (Set.Ici (1 : ℝ)) log :=
    strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ici_subset_Ioi.mpr zero_lt_one) (convex_Ici _)
  have hcont : ContinuousOn log (Set.Ici (1 : ℝ)) :=
    continuousOn_log.mono (fun _ hw => (zero_lt_one.trans_le hw).ne')
  have hj := hc.le_map_integral hcont isClosed_Ici
    (f := fun w => 1 + z w) (hz.mono fun _ hw => le_add_of_nonneg_right hw)
    ((integrable_const _).fun_add hi) (log_int hi hz)
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul] at hj
  change (∫ w, log (1 + s.x w) ∂s.μ) / 2 + (∫ w, log (1 + s.y w) ∂s.μ) / 2 ≤ _
  rw [← add_div, ← integral_add (log_int s.ix hx) (log_int s.iy hy), he]
  exact div_le_div_of_nonneg_right (hj.trans (log_le_log hpos (add_le_add le_rfl hsum)))
    (by norm_num)

/-- The two-phase schedule attains the upper bound with an operational
rate pair. Its two time fractions are P/(P+Q) and Q/(P+Q). -/
theorem division_maximum (a b : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    ∃ s : Turns P Q, s.pair ∈ Operational.region a b P Q ∧
      s.pair.1 + s.pair.2 = log (1 + (P + Q)) / 2 := by
  let c := P / (P + Q)
  let d := Q / (P + Q)
  have ht := add_pos hp hq
  have hc : 0 ≤ c := (div_pos hp ht).le
  have hd : 0 ≤ d := (div_pos hq ht).le
  have hcd : c + d = 1 := by unfold c d; rw [← add_div, div_self ht.ne']
  let μ : Measure Bool := ENNReal.ofReal c • Measure.dirac true +
    ENNReal.ofReal d • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hc hd, hcd, ENNReal.ofReal_one]
  have hi (f : Bool → ℝ) : (∫ w, f w ∂μ) = c * f true + d * f false := by
    have hf : Integrable f μ := Integrable.of_finite
    obtain ⟨hl, hr⟩ := integrable_add_measure.mp hf
    dsimp only [μ]
    rw [integral_add_measure hl hr, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd,
      smul_eq_mul, smul_eq_mul]
  let x := fun w : Bool => if w then P + Q else 0
  let y := fun w : Bool => if w then 0 else P + Q
  let s : Turns P Q :=
    { Ω := Bool
      μ := μ
      x := x
      y := y
      valid := ae_of_all _ fun w => by cases w <;> simp [x, y, ht.le]
      ix := Integrable.of_finite
      iy := Integrable.of_finite
      px := by rw [hi]; simp [x, c, div_mul_cancel₀ _ ht.ne']
      py := by rw [hi]; simp [y, d, div_mul_cancel₀ _ ht.ne'] }
  have he : s.pair =
      (c * (log (1 + (P + Q)) / 2), d * (log (1 + (P + Q)) / 2)) := by
    change ((∫ w, log (1 + x w) ∂μ) / 2, (∫ w, log (1 + y w) ∂μ) / 2) = _
    rw [hi, hi]
    simp [x, y, mul_div_assoc]
  refine ⟨s, he.symm ▸ division_achievable a b hp hq, ?_⟩
  rw [he]
  dsimp only
  rw [← add_mul, hcd, one_mul]

/-- At least one time-division schedule attains the operational sum capacity. -/
def Optimal (a b P Q : ℝ) : Prop :=
  ∃ s : Turns P Q, s.pair ∈ Operational.region a b P Q ∧
    s.pair.1 + s.pair.2 = Operational.sumCapacity a b P Q

theorem optimal_iff (a b : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    Optimal a b P Q ↔ Operational.sumCapacity a b P Q = log (1 + (P + Q)) / 2 := by
  constructor
  · rintro ⟨s, _, hs⟩
    exact le_antisymm (hs.symm.trans_le s.upper) (division_le a b hp hq)
  · intro h
    obtain ⟨s, hmem, hs⟩ := division_maximum a b hp hq
    exact ⟨s, hmem, hs.trans h.symm⟩

theorem optimal_iff_equal (a b : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    Optimal a b P Q ↔
      Operational.sumCapacity a b ((P + Q) / 2) ((P + Q) / 2) = division ((P + Q) / 2) :=
  (optimal_iff a b hp hq).trans (division_iff_equal a b hp hq)

/-- The interval in the equal-budget result transfers without changing
either endpoint. Only the scaled average power enters the test. -/
theorem criterion {a b g lo hi : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (equal : ∀ p : ℝ, 0 < p → (Operational.sumCapacity a b p p = division p ↔
      lo ≤ g ^ 2 * p ∧ g ^ 2 * p ≤ hi)) :
    Optimal a b P Q ↔ lo ≤ g ^ 2 * (P + Q) / 2 ∧ g ^ 2 * (P + Q) / 2 ≤ hi := by
  rw [optimal_iff_equal a b hp hq, equal _ (half_pos (add_pos hp hq)), mul_div_assoc]

end Schedules

end Six.Budgets
