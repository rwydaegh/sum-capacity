import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-!
# Finite lists of normalized letter profiles

The type `A` indexes admissible tuples of arbitrary lengths. A tuple records
finitely many entropy functions on a common coefficient space and finitely
many power values. We sample this data on a finite grid, then select actual
tuples by taking a finite net inside the range of the sample map.
-/

noncomputable section

namespace Letters.Profiles

variable {A K I J : Type*}

private theorem finite_net {X : Type*} [PseudoMetricSpace X] (g : A → X)
    (hg : TotallyBounded (Set.range g)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset A, ∀ a, ∃ b ∈ s, dist (g a) (g b) < ε := by
  obtain ⟨t, hsub, ht, hcover⟩ := Metric.finite_approx_of_totallyBounded hg ε hε
  have him : t ⊆ g '' Set.univ := by rwa [Set.image_univ]
  obtain ⟨u, _, hu, rfl⟩ := ht.exists_subset_finite_image_eq him
  refine ⟨hu.toFinset, fun a => ?_⟩
  obtain ⟨_, hy, hd⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_range_self a))
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨b, hu.mem_toFinset.mpr hb, hd⟩

private theorem finite_records {T : Type*} [Fintype T] (g : A → T → ℝ)
    {B ε : ℝ} (hg : ∀ a i, |g a i| ≤ B) (hε : 0 < ε) :
    ∃ s : Finset A, ∀ a, ∃ b ∈ s, ∀ i, |g a i - g b i| < ε := by
  have hbox : Set.range g ⊆ Set.Icc (fun _ => -B) (fun _ => B) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun i => (abs_le.mp (hg a i)).1, fun i => (abs_le.mp (hg a i)).2⟩
  obtain ⟨s, hs⟩ := finite_net g (isCompact_Icc.totallyBounded.subset hbox) hε
  refine ⟨s, fun a => ?_⟩
  obtain ⟨b, hb, hd⟩ := hs a
  exact ⟨b, hb, fun i => by simpa only [Real.dist_eq] using (dist_le_pi_dist _ _ i).trans_lt hd⟩

variable [PseudoMetricSpace K] [CompactSpace K] [Fintype I] [Fintype J]

/-- One tuple matches all profiles on the entire compact space and all recorded powers.
No topology or dimension bound on the set of admissible tuples is required. -/
theorem finite_representatives (f : A → I → K → ℝ) (power : A → J → ℝ)
    {B ε : ℝ} (hf : ∀ a i c, |f a i c| ≤ B) (hp : ∀ a j, |power a j| ≤ B)
    (heq : Equicontinuous (fun p : A × I => f p.1 p.2)) (hε : 0 < ε) :
    ∃ s : Finset A, ∀ a, ∃ b ∈ s,
      (∀ i c, |f a i c - f b i c| < ε) ∧ (∀ j, |power a j - power b j| < ε) := by
  classical
  have he : 0 < ε / 3 := by linarith
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformEquicontinuous_iff.mp
    (CompactSpace.uniformEquicontinuous_of_equicontinuous heq) (ε / 3) he
  obtain ⟨grid, hgrid⟩ := finite_net (id : K → K)
    (isCompact_univ.totallyBounded.subset (Set.subset_univ _)) hδ
  let sample (a : A) : (I × ↥grid) ⊕ J → ℝ :=
    Sum.elim (fun p => f a p.1 p.2) (power a)
  have hsample : ∀ a i, |sample a i| ≤ B := by
    rintro a (⟨i, c⟩ | j)
    · exact hf a i c
    · exact hp a j
  obtain ⟨s, hs⟩ := finite_records sample hsample he
  refine ⟨s, fun a => ?_⟩
  obtain ⟨b, hb, hmatch⟩ := hs a
  refine ⟨b, hb, ?_, fun j => (hmatch (.inr j)).trans (by linarith)⟩
  intro i c
  obtain ⟨x, hx, hd⟩ := hgrid c
  have hm : |f a i x - f b i x| < ε / 3 := hmatch (.inl (i, ⟨x, hx⟩))
  have ha : dist (f a i c) (f a i x) < ε / 3 := hosc c x hd (a, i)
  have hb' : dist (f b i x) (f b i c) < ε / 3 :=
    hosc x c ((dist_comm x c).trans_lt hd) (b, i)
  rw [← Real.dist_eq] at hm ⊢
  exact (dist_triangle4 _ (f a i x) (f b i x) _).trans_lt (by linarith)

/-- A finite collection of positive dimensions admits positive integral repetition counts. -/
theorem common_length (s : Finset A) (n : A → ℕ) (hn : ∀ a, 0 < n a) :
    ∃ d : ℕ, 0 < d ∧ ∀ a ∈ s, ∃ k : ℕ, 0 < k ∧ n a * k = d := by
  have hpos : 0 < ∏ a ∈ s, n a := Finset.prod_pos fun i _ => hn i
  refine ⟨_, hpos, fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n ha
  refine ⟨k, Nat.pos_of_ne_zero ?_, hk.symm⟩
  intro hz
  rw [hk, hz, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- If independent repetitions preserve each normalized statistic, the list itself
can be selected at one length. The only required closure property is stated explicitly. -/
theorem finite_one_length (f : A → I → K → ℝ) (power : A → J → ℝ) (n : A → ℕ)
    (hn : ∀ a, 0 < n a)
    (hrep : ∀ a k, 0 < k → ∃ b, n b = n a * k ∧ f b = f a ∧ power b = power a)
    {B ε : ℝ} (hf : ∀ a i c, |f a i c| ≤ B) (hp : ∀ a j, |power a j| ≤ B)
    (heq : Equicontinuous (fun p : A × I => f p.1 p.2)) (hε : 0 < ε) :
    ∃ (d : ℕ) (s : Finset A), 0 < d ∧ (∀ b ∈ s, n b = d) ∧
      ∀ a, ∃ b ∈ s,
        (∀ i c, |f a i c - f b i c| < ε) ∧ (∀ j, |power a j - power b j| < ε) := by
  classical
  obtain ⟨s, hs⟩ := finite_representatives f power hf hp heq hε
  obtain ⟨d, hd, hdiv⟩ := common_length s n hn
  have hex (a : ↥s) : ∃ b, n b = d ∧ f b = f a ∧ power b = power a := by
    obtain ⟨k, hk, hdim⟩ := hdiv a a.property
    exact hdim ▸ hrep a k hk
  choose repeatLetter hlen hfunc hpow using hex
  refine ⟨d, Finset.univ.image repeatLetter, hd, ?_, fun a => ?_⟩
  · intro b hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
    exact hlen c
  · obtain ⟨b, hb, hmatch⟩ := hs a
    let c : ↥s := ⟨b, hb⟩
    refine ⟨repeatLetter c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hfunc, hpow]
    exact hmatch

/-- Scalar two-sender coefficients after normalizing the signal and noise together. -/
def hemisphere : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 ∧ 0 ≤ p.2.2}

theorem hemisphere_compact : IsCompact hemisphere := by
  refine (isCompact_Icc (a := ((-1 : ℝ), -1, 0)) (b := ((1 : ℝ), 1, 1))).of_isClosed_subset ?_ ?_
  · have hs : Continuous (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by fun_prop
    have hw : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := by fun_prop
    exact (isClosed_eq hs (continuous_const (y := 1))).inter
      (isClosed_le (continuous_const (y := 0)) hw)
  · rintro ⟨u, v, w⟩ ⟨he, hw⟩
    change u ^ 2 + v ^ 2 + w ^ 2 = 1 at he
    change 0 ≤ w at hw
    change (-1 ≤ u ∧ -1 ≤ v ∧ 0 ≤ w) ∧ (u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1)
    refine ⟨⟨?_, ?_, hw⟩, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w, sq_nonneg (u + 1),
        sq_nonneg (u - 1), sq_nonneg (v + 1), sq_nonneg (v - 1), sq_nonneg (w - 1)]

/-- This map covers every real channel, including zero and arbitrarily large gains. -/
def normalize (x y : ℝ) : ↥hemisphere :=
  let r := Real.sqrt (x ^ 2 + y ^ 2 + 1)
  ⟨(x / r, y / r, 1 / r), by
    have h : 0 < x ^ 2 + y ^ 2 + 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    change (x / r) ^ 2 + (y / r) ^ 2 + (1 / r) ^ 2 = 1 ∧ 0 ≤ 1 / r
    constructor
    · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, one_pow, Real.sq_sqrt h.le,
        div_self h.ne']
    · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)⟩

/-- Restore the profile's channel-dependent scale in ordinary nats. -/
def physical (f : ↥hemisphere → ℝ) (x y : ℝ) : ℝ :=
  Real.log (x ^ 2 + y ^ 2 + 1) / 2 + f (normalize x y)

/-- One finite list, chosen before the channel coefficients, controls all the
unbounded physical profiles as well as both senders' recorded powers. -/
theorem finite_scalar_list (f : A → I → ↥hemisphere → ℝ) (power : A → Fin 2 → ℝ)
    (n : A → ℕ) (hn : ∀ a, 0 < n a)
    (hrep : ∀ a k, 0 < k → ∃ b, n b = n a * k ∧ f b = f a ∧ power b = power a)
    {B ε : ℝ} (hf : ∀ a i c, |f a i c| ≤ B) (hp : ∀ a j, |power a j| ≤ B)
    (heq : Equicontinuous (fun p : A × I => f p.1 p.2)) (hε : 0 < ε) :
    ∃ (d : ℕ) (s : Finset A), 0 < d ∧ (∀ b ∈ s, n b = d) ∧
      ∀ a, ∃ b ∈ s, (∀ i x y, |physical (f a i) x y - physical (f b i) x y| < ε) ∧
        (∀ j, |power a j - power b j| < ε) := by
  let : CompactSpace ↥hemisphere := isCompact_iff_compactSpace.mp hemisphere_compact
  obtain ⟨d, s, hd, hn', hs⟩ := finite_one_length f power n hn hrep hf hp heq hε
  refine ⟨d, s, hd, hn', fun a => ?_⟩
  obtain ⟨b, hb, hprof, hpow⟩ := hs a
  refine ⟨b, hb, fun i x y => ?_, hpow⟩
  simpa only [physical, add_sub_add_left_eq_sub] using hprof i (normalize x y)

/-- Residual noise variance after adding independent jitter of variance `t`. -/
def variance (t : ℝ) (p : ↥hemisphere) : ℝ :=
  p.val.2.2 ^ 2 + t * (p.val.1 ^ 2 + p.val.2.1 ^ 2)

theorem variance_bounds {t : ℝ} (ht' : t ≤ 1) (p : ↥hemisphere) :
    t ≤ variance t p ∧ variance t p ≤ 1 := by
  have he : p.val.1 ^ 2 + p.val.2.1 ^ 2 + p.val.2.2 ^ 2 = 1 := p.property.1
  unfold variance
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg p.val.2.2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht')
      (add_nonneg (sq_nonneg p.val.1) (sq_nonneg p.val.2.1))]

/-- The two costs are displacement of the discrete signal at fixed noise variance,
and change of noise variance at fixed signal. -/
def oscillation (B t : ℝ) (p q : ↥hemisphere) : ℝ :=
  let d := Real.sqrt B * (|p.val.1 - q.val.1| + |p.val.2.1 - q.val.2.1|)
  d / Real.sqrt (variance t p) + d ^ 2 / (2 * variance t p) +
    |Real.log (variance t p) - Real.log (variance t q)| / 2

omit [Fintype I] in
/-- The scalar displacement and log-variance bounds give equicontinuity across
all lengths, including at the boundary where the thermal coefficient vanishes. -/
theorem equicontinuous_of_oscillation (f : A → I → ↥hemisphere → ℝ)
    {B t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h : ∀ a i p q, |f a i p - f a i q| ≤ oscillation B t p q) :
    Equicontinuous (fun z : A × I => f z.1 z.2) := by
  have hvar : Continuous (variance t) := by unfold variance; fun_prop
  have hlog := hvar.log (fun p => (ht.trans_le (variance_bounds ht' p).1).ne')
  intro p
  apply Metric.equicontinuousAt_of_continuity_modulus (oscillation B t p)
  · have hc : Continuous (oscillation B t p) := by
      let d (q : ↥hemisphere) := Real.sqrt B * (|p.val.1 - q.val.1| + |p.val.2.1 - q.val.2.1|)
      have hd : Continuous d := by unfold d; fun_prop
      exact ((hd.div_const (Real.sqrt (variance t p))).add
        ((hd.pow 2).div_const (2 * variance t p))).add
        (((continuous_const (y := Real.log (variance t p))).sub hlog).abs.div_const 2)
    have hz : oscillation B t p p = 0 := by simp [oscillation]
    simpa only [hz] using hc.continuousAt (x := p) |>.tendsto
  · exact Filter.Eventually.of_forall fun q z => by
      simpa only [Real.dist_eq] using h z.1 z.2 p q

end Letters.Profiles
