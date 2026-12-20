import Letters.OperationalFano

/-! Converse for the operational region. A reliable block code is one
private letter. Fano gives a quantitative rate loss at its actual
block length. Passing to the closure of the union over lengths gives
the sum-capacity converse. -/

noncomputable section

namespace Letters.Operational

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {n : ℕ} (u v : User n) (a b : ℝ)

/-- The four decoding rows coincide when both labels are constant. -/
theorem User.row_eq (i j : Bool) :
    Channel.row a u.input v.input i j = Channel.row a u.input v.input true true := by
  have he (r s : Bool) : Channel.output a u.input v.input r s =
      Smoothed.entropy (u.messages v) (u.signal v a) := by
    cases r <;> cases s
    · exact GaussianChannel.entropyGiven_indep (μ := u.messages v) (L := fun _ => ())
        measurable_const (u.measurable_signal v a) (indepFun_const_right _ ())
    · exact GaussianChannel.entropyGiven_indep (μ := u.messages v) (L := fun _ => ())
        measurable_const (u.measurable_signal v a) (indepFun_const_right _ ())
    · exact GaussianChannel.entropyGiven_indep (μ := u.messages v) (L := fun _ => ())
        measurable_const (u.measurable_signal v a) (indepFun_const_right _ ())
    · exact GaussianChannel.entropyGiven_indep (μ := u.messages v) (L := fun _ => ((), ()))
        measurable_const (u.measurable_signal v a) (indepFun_const_right _ ((), ()))
  rw [Channel.row, Channel.row, he, he]

/-- Every nonnegative pair below the two individual information rates
is attained with a single state and no common rates. -/
theorem code_letter {P Q : ℝ} (hn : 0 < n) (hu : u.energy P) (hv : v.energy Q)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h₁ : r ≤ Channel.row a u.input v.input true true / 2)
    (h₂ : s ≤ Channel.row b v.input u.input true true / 2) :
    (r, s) ∈ Averaging.region (Channel.laws a b n) P Q := by
  refine ⟨_, Channel.single_mem a b u.input v.input hn le_rfl,
    (Channel.single_feasible ..).mpr ⟨u.power_le hn hu, v.power_le hn hv⟩,
    ⟨2 * r, 0, 2 * s, 0⟩, ?_, ?_⟩
  · have h₃ (i j : Bool) : 2 * r ≤ Channel.row a u.input v.input i j := by
      rw [u.row_eq]
      linarith only [h₁]
    have h₄ (i j : Bool) : 2 * s ≤ Channel.row b v.input u.input i j := by
      rw [v.row_eq]
      linarith only [h₂]
    rw [Channel.single_average]
    refine ⟨⟨by positivity, le_rfl, by positivity, le_rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Channel.rows, add_zero]
    · exact h₃ true true
    · exact h₃ false true
    · exact h₃ true false
    · exact h₃ false false
    · exact h₄ true true
    · exact h₄ false true
    · exact h₄ true false
    · exact h₄ false false
  · simp only [Rates.pair, add_zero, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Use a lower bound on the message rate before multiplying by the
success probability. This avoids any upper bound on the alphabet size. -/
theorem User.discounted {ε r : ℝ} (hn : 0 < n) (hε : ε ≤ 1) (he : u.error v a ≤ ε)
    (hr : r - ε ≤ u.rate) (hl : 1 / (n : ℝ) ≤ ε) :
    max 0 ((r - ε) * (1 - ε) - ε) ≤ Channel.row a u.input v.input true true / 2 := by
  refine max_le (div_nonneg (Channel.row_nonneg ..) (by norm_num)) ?_
  exact (sub_le_sub (mul_le_mul hr (sub_le_sub_left he 1)
    (sub_nonneg.mpr hε) u.rate_nonneg) hl).trans (u.fano v a hn)

/-- The union is over all finite maximum letter lengths. -/
def letters (a b P Q : ℝ) : Set (ℝ × ℝ) :=
  ⋃ d : ℕ, Averaging.region (Channel.laws a b d) P Q

private def discountedPair (z : ℝ × ℝ) (ε : ℝ) :=
  (max 0 ((z.1 - ε) * (1 - ε) - ε), max 0 ((z.2 - ε) * (1 - ε) - ε))

variable {P Q : ℝ}

private theorem discounted_mem {z : ℝ × ℝ} (hz : z ∈ region a b P Q)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    discountedPair z ε ∈ letters a b P Q := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm, hNm, c, d, hc, hd, h₁, h₂, he⟩ := hz.2.2 ε hε (N + 1)
  have hl : 1 / (m : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity) (show (N : ℝ) + 1 ≤ m by exact_mod_cast hNm)).trans hN.le
  refine Set.mem_iUnion.mpr ⟨m, code_letter c d a b hm hc hd (le_max_left _ _) (le_max_left _ _)
    (c.discounted d a hm hε' ((first_le_error c d a b).trans he) h₁ hl)
    (d.discounted c b hm hε' ((second_le_error c d a b).trans he) h₂ hl)⟩

/-- Every operational rate pair is a limit of private letters. -/
theorem converse_region : region a b P Q ⊆ closure (letters a b P Q) := by
  intro z hz
  have ht : Continuous (discountedPair z) := by unfold discountedPair; fun_prop
  have h0 : discountedPair z 0 = z := by
    simp [discountedPair, max_eq_right hz.1, max_eq_right hz.2.1]
  have hl : Tendsto (discountedPair z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa only [h0] using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply mem_closure_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
  exact discounted_mem a b hz hε (le_of_lt hε')

/-- The tolerance definition already includes boundary points. -/
theorem region_closed : IsClosed (region a b P Q) := by
  apply isClosed_of_closure_subset
  intro z hz
  have hx : 0 ≤ z.1 := closure_minimal
    (show region a b P Q ⊆ {w | 0 ≤ w.1} from fun _ hw => hw.1)
    (isClosed_le continuous_const continuous_fst) hz
  have hy : 0 ≤ z.2 := closure_minimal
    (show region a b P Q ⊆ {w | 0 ≤ w.2} from fun _ hw => hw.2.1)
    (isClosed_le continuous_const continuous_snd) hz
  refine ⟨hx, hy, ?_⟩
  intro ε hε N
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (by positivity)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hwz
  obtain ⟨m, hm, hNm, c, d, hc, hd, h₁, h₂, he⟩ := hw.2.2 (ε / 2) (by positivity) N
  exact ⟨m, hm, hNm, c, d, hc, hd,
    by linarith only [h₁, (abs_lt.mp hwz.1).2],
    by linarith only [h₂, (abs_lt.mp hwz.2).2], by linarith only [he, hε]⟩

private theorem letter_upper {d : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ Averaging.region (Channel.laws a b d) P Q) : z.1 + z.2 ≤ 1 + P + Q := by
  obtain ⟨s, hs, hp, r, hr, rfl⟩ := hz
  rw [Rates.pair_sum]
  exact Channel.sum_le a b hs hp hr

/-- Uniform in the length. This step uses the individual channel bounds
only to justify taking real suprema. -/
theorem sum_le {z : ℝ × ℝ} (hz : z ∈ region a b P Q) : z.1 + z.2 ≤ 1 + P + Q := by
  have he : letters a b P Q ⊆ {w | w.1 + w.2 ≤ 1 + P + Q} := by
    intro w hw
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hw
    exact letter_upper a b hd
  exact closure_minimal he (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    (converse_region a b hz)

theorem bddAbove : BddAbove ((fun z : ℝ × ℝ => z.1 + z.2) '' region a b P Q) := by
  refine ⟨1 + P + Q, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact sum_le a b hz

theorem le_sumCapacity {z : ℝ × ℝ} (hz : z ∈ region a b P Q) :
    z.1 + z.2 ≤ sumCapacity a b P Q :=
  le_csSup (bddAbove a b) ⟨z, hz, rfl⟩

theorem sumCapacity_nonneg (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ sumCapacity a b P Q := by
  simpa only [zero_add] using le_sumCapacity a b (zero_mem a b hP hQ)

private theorem H_le (d : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ Averaging.region (Channel.laws a b d) P Q, z.1 + z.2 ≤ c) :
    Averaging.H (Channel.laws a b d) P Q ≤ c := by
  unfold Averaging.H
  rcases (Averaging.region (Channel.laws a b d) P Q).eq_empty_or_nonempty with he | he
  · rw [he, closure_empty, Set.image_empty, Real.sSup_empty]
    exact hc
  refine csSup_le (he.closure.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hs : Averaging.region (Channel.laws a b d) P Q ⊆ {w | w.1 + w.2 ≤ c} := fun w hw => h w hw
  exact closure_minimal hs (isClosed_le (continuous_fst.add continuous_snd) continuous_const) hz

theorem lengths_bounded (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    BddAbove (Set.range (fun d => Averaging.H (Channel.laws a b d) P Q)) := by
  refine ⟨1 + P + Q, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact H_le a b d (by positivity) fun _ hz => letter_upper a b hz

/-- The converse direction of the operational sum-capacity formula. -/
theorem converse (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    sumCapacity a b P Q ≤ ⨆ d : ℕ, Averaging.H (Channel.laws a b d) P Q := by
  let c := ⨆ d : ℕ, Averaging.H (Channel.laws a b d) P Q
  have he : letters a b P Q ⊆ {w | w.1 + w.2 ≤ c} := by
    intro w hw
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hw
    have hu : w.1 + w.2 ≤ Averaging.H (Channel.laws a b d) P Q :=
      le_csSup (Channel.bddAbove a b d P Q) ⟨w, subset_closure hd, rfl⟩
    exact hu.trans (le_ciSup (lengths_bounded a b hP hQ) d)
  have hn : (region a b P Q).Nonempty := ⟨_, zero_mem a b hP hQ⟩
  refine csSup_le (hn.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact closure_minimal he (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    (converse_region a b hz)

/-- No letter has length zero. -/
theorem no_zero_length (z : ℝ × ℝ) (hz : z ∈ Averaging.region (Channel.laws a b 0) P Q) :
    False := by
  obtain ⟨s, hs, _⟩ := hz
  simp only [Channel.laws, Set.mem_ofPred_eq] at hs
  obtain ⟨_, m, hm, hm', _⟩ := hs.exists
  exact (not_le_of_gt hm) hm'

/-- The remaining coding direction need only provide the unclosed
finite-length regions. The tolerance definition absorbs closure. -/
theorem region_equality
    (forward : ∀ d : ℕ, 0 < d → Averaging.region (Channel.laws a b d) P Q ⊆ region a b P Q) :
    region a b P Q = closure (letters a b P Q) := by
  refine Set.Subset.antisymm (converse_region a b) (closure_minimal ?_ (region_closed a b))
  intro z hz
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hz
  cases d with
  | zero => exact (no_zero_length a b z hd).elim
  | succ k => exact forward _ (Nat.succ_pos k) hd

theorem equality (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (forward : ∀ d : ℕ, 0 < d → Averaging.region (Channel.laws a b d) P Q ⊆ region a b P Q) :
    sumCapacity a b P Q = ⨆ d : ℕ, Averaging.H (Channel.laws a b d) P Q := by
  refine le_antisymm (converse a b hP hQ)
    (ciSup_le fun d => H_le a b d (sumCapacity_nonneg a b hP hQ) ?_)
  intro z hz
  apply le_sumCapacity a b
  rw [region_equality a b forward]
  exact subset_closure (Set.mem_iUnion.mpr ⟨d, hz⟩)

end Letters.Operational

