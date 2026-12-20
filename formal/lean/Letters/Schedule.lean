import Letters.FiniteChannel
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.SpecificLimits.Basic

/-! Approximate an arbitrary public distribution on bounded-length letters
by equally frequent finite-alphabet states. Only the ten integrable
statistics are averaged. The conditional input laws need no measurable
selection as functions of the public state. -/

noncomputable section

namespace Letters.Schedule

open MeasureTheory Averaging Channel Filter
open scoped Topology

/-- A finite-alphabet pair with a common length bounded by `d`. -/
structure State (d : ℕ) where
  n : ℕ
  hn : 0 < n
  hd : n ≤ d
  x : Input n
  y : Input n
  hx : x.FiniteAlphabet
  hy : y.FiniteAlphabet

variable {d m : ℕ}

def meanRows (a b : ℝ) (f : Fin m → State d) : Rows :=
  ⟨(∑ i, (rows a b (f i).x (f i).y).a₁) / m,
   (∑ i, (rows a b (f i).x (f i).y).b₁) / m,
   (∑ i, (rows a b (f i).x (f i).y).c₁) / m,
   (∑ i, (rows a b (f i).x (f i).y).d₁) / m,
   (∑ i, (rows a b (f i).x (f i).y).a₂) / m,
   (∑ i, (rows a b (f i).x (f i).y).b₂) / m,
   (∑ i, (rows a b (f i).x (f i).y).c₂) / m,
   (∑ i, (rows a b (f i).x (f i).y).d₂) / m⟩

/-- Coordinatewise error in the eight decoding bounds. -/
structure Close (x z : Rows) (ε : ℝ) : Prop where
  a₁ : |x.a₁ - z.a₁| < ε
  b₁ : |x.b₁ - z.b₁| < ε
  c₁ : |x.c₁ - z.c₁| < ε
  d₁ : |x.d₁ - z.d₁| < ε
  a₂ : |x.a₂ - z.a₂| < ε
  b₂ : |x.b₂ - z.b₂| < ε
  c₂ : |x.c₂ - z.c₂| < ε
  d₂ : |x.d₂ - z.d₂| < ε

private inductive Coord
  | p | q | a₁ | b₁ | c₁ | d₁ | a₂ | b₂ | c₂ | d₂
  deriving DecidableEq

private instance : Fintype Coord where
  elems := {.p, .q, .a₁, .b₁, .c₁, .d₁, .a₂, .b₂, .c₂, .d₂}
  complete i := by cases i <;> decide

private abbrev Stats := Coord → ℝ

private def pack (p q : ℝ) (r : Rows) : Stats
  | .p => p
  | .q => q
  | .a₁ => r.a₁
  | .b₁ => r.b₁
  | .c₁ => r.c₁
  | .d₁ => r.d₁
  | .a₂ => r.a₂
  | .b₂ => r.b₂
  | .c₂ => r.c₂
  | .d₂ => r.d₂

private def point (a b : ℝ) (s : State d) : Stats :=
  pack s.x.power s.y.power (rows a b s.x s.y)

section Empirical

variable {X : Type*} (f : X → Stats)

private def mean {I : Type} [Fintype I] (x : I → X) : Stats :=
  fun i => (∑ j, f (x j) i) / Fintype.card I

private def means : Set Stats :=
  {z | ∃ m : ℕ, 0 < m ∧ ∃ x : Fin m → X, z = mean f x}

private theorem mean_mem {I : Type} [Fintype I] (hi : 0 < Fintype.card I) (x : I → X) :
    mean f x ∈ means f := by
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, hi, x ∘ e.symm, ?_⟩
  funext i
  simp only [mean, Fintype.card_fin, Function.comp_apply]
  rw [e.symm.sum_comp (fun j => f (x j) i)]

private theorem point_mem (x : X) : f x ∈ means f := by
  refine ⟨1, Nat.one_pos, fun _ => x, ?_⟩
  funext i
  simp [mean]

/-- Make equal-weight copies on the Cartesian product of both index sets.
The two groups contain `k` and `N-k` copies of the product. -/
private theorem mix_mem {l N k : ℕ} (hm : 0 < m) (hl : 0 < l)
    (x : Fin m → X) (y : Fin l → X) (hN : 0 < N) (hk : k ≤ N) :
    ((k : ℝ) / N) • mean f x + (1 - (k : ℝ) / N) • mean f y ∈ means f := by
  let T := (Fin k × Fin m × Fin l) ⊕ (Fin (N - k) × Fin l × Fin m)
  let z : T → X := Sum.elim (fun p => x p.2.1) (fun p => y p.2.1)
  have hc : Fintype.card T = N * (m * l) := by
    simp only [T, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [mul_comm l m, ← add_mul, Nat.add_sub_of_le hk]
  convert! mean_mem f (I := T) (by rw [hc]; positivity) z using 1
  funext i
  simp only [mean, hc, Fintype.card_fin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [z, T, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Nat.cast_mul, Nat.cast_sub hk]
  field_simp

private theorem mix_closure {x y : Stats} (hx : x ∈ means f) (hy : y ∈ means f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ closure (means f) := by
  let c (N : ℕ) := (⌊a * N⌋₊ : ℝ) / N
  have hc : Tendsto c atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun N => 1 - c N) atTop (𝓝 b) := by
    simpa only [show 1 - a = b by linarith] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  suffices hh : ∀ᶠ N in atTop, c N • x + (1 - c N) • y ∈ means f from
    mem_closure_of_tendsto
      ((hc.smul tendsto_const_nhds).add (hd.smul tendsto_const_nhds)) hh
  obtain ⟨m, hm, X, rfl⟩ := hx
  obtain ⟨l, hl, Y, rfl⟩ := hy
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine mix_mem f hm hl X Y hN ?_
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_left (by positivity) (by linarith)

/-- Rounding one mixing coefficient is enough to get convexity. -/
private theorem convex : Convex ℝ (closure (means f)) := by
  intro x hx y hy a b ha hb hab
  let h (z : Stats × Stats) := a • z.1 + b • z.2
  have hc : Continuous h := by unfold h; fun_prop
  have hm : (x,y) ∈ closure (means f ×ˢ means f) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  have hs : means f ×ˢ means f ⊆ h ⁻¹' closure (means f) :=
    fun z hz => mix_closure f hz.1 hz.2 ha hb hab
  exact closure_minimal hs (isClosed_closure.preimage hc) hm

end Empirical

section Channel

variable {a b : ℝ} {s : Scheme.{0}}

private theorem law_mem {n : ℕ} (hn : 0 < n) (hd : n ≤ d) (x y : Input n) :
    pack x.power y.power (rows a b x y) ∈ closure (means (point (d := d) a b)) := by
  obtain ⟨X,Y,hf,hx,hy,hr,ht⟩ := finite_approximation a b x y
  let z (k : ℕ) : State d := ⟨n, hn, hd, X k, Y k, (hf k).1, (hf k).2.1⟩
  have hc : Tendsto (fun k => point a b (z k)) atTop
      (𝓝 (pack x.power y.power (rows a b x y))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i
    · exact hx
    · exact hy
    · exact hr true true
    · exact hr false true
    · exact hr true false
    · exact hr false false
    · exact ht true true
    · exact ht false true
    · exact ht true false
    · exact ht false false
  exact mem_closure_of_tendsto hc (Eventually.of_forall fun k => point_mem _ _)

private def sample (s : Scheme.{0}) (ω : s.Ω) := pack (s.p ω) (s.q ω) (s.x ω)

private theorem sample_int (s : Scheme.{0}) (i : Coord) :
    Integrable (fun ω => sample s ω i) s.μ := by
  cases i
  · exact s.int_p
  · exact s.int_q
  · exact s.int_a₁
  · exact s.int_b₁
  · exact s.int_c₁
  · exact s.int_d₁
  · exact s.int_a₂
  · exact s.int_b₂
  · exact s.int_c₂
  · exact s.int_d₂

private def target (s : Scheme.{0}) :=
  pack (∫ ω, s.p ω ∂s.μ) (∫ ω, s.q ω ∂s.μ) (average s)

private theorem target_mem (hs : s ∈ laws a b d) :
    target s ∈ closure (means (point (d := d) a b)) := by
  have he : target s = ∫ ω, sample s ω ∂s.μ := by
    funext i
    rw [eval_integral (sample_int s)]
    cases i <;> rfl
  rw [he]
  refine (convex _).integral_mem isClosed_closure ?_ (Integrable.of_eval (sample_int s))
  change ∀ᵐ h ∂s.μ, ∃ n : ℕ, 0 < n ∧ n ≤ d ∧ ∃ x y : Input n,
    s.x h = rows a b x y ∧ s.p h = x.power ∧ s.q h = y.power at hs
  filter_upwards [hs] with ω h
  obtain ⟨n, hn, hd, x, y, hr, hp, hq⟩ := h
  rw [sample, hp, hq, hr]
  exact law_mem hn hd x y

private theorem zero_mem (hd : 0 < d) :
    (0 : Stats) ∈ closure (means (point (d := d) a b)) := by
  have h := law_mem (a := a) (b := b) Nat.one_pos hd (silent 1) (silent 1)
  have he : pack (silent 1).power (silent 1).power (rows a b (silent 1) (silent 1)) = 0 := by
    funext i
    cases i <;> simp [pack, rows, silent_power, silent_row]
  rwa [he] at h

private theorem positive_length (hs : s ∈ laws a b d) : 0 < d := by
  change ∀ᵐ h ∂s.μ, ∃ n : ℕ, 0 < n ∧ n ≤ d ∧ ∃ x y : Input n,
    s.x h = rows a b x y ∧ s.p h = x.power ∧ s.q h = y.power at hs
  obtain ⟨_,_,hn,hd,_⟩ := hs.exists
  exact hn.trans_le hd

end Channel

variable {a b P Q ε : ℝ} {s : Scheme.{0}}

/-- Move slightly toward silence before taking a finite approximation.
The target can attain either budget exactly. -/
private theorem strict_point (hs : s ∈ laws a b d) (hp : Feasible s P Q)
    (hP : 0 < P) (hQ : 0 < Q) (hε : 0 < ε) :
    ∃ z ∈ means (point (d := d) a b), z .p < P ∧ z .q < Q ∧ dist z (target s) < ε := by
  have ht : Tendsto (fun c : ℝ => c • target s) (𝓝[<] 1) (𝓝 (target s)) := by
    have h : Tendsto (fun c : ℝ => c • target s) (𝓝[<] 1) (𝓝 ((1 : ℝ) • target s)) :=
      (continuous_id.smul continuous_const).continuousWithinAt
    rwa [one_smul] at h
  obtain ⟨c, hc, hc', he⟩ := ((show ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 < c from
    (lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
    ((show ∀ᶠ c in 𝓝[<] (1 : ℝ), c < 1 from self_mem_nhdsWithin).and
      (Metric.tendsto_nhds.mp ht _ hε))).exists
  have hm := convex (point (d := d) a b) (target_mem hs) (zero_mem (positive_length hs))
    hc.le (sub_nonneg.mpr hc'.le) (add_sub_cancel _ _)
  rw [smul_zero, add_zero] at hm
  have hu : (c • target s) Coord.p < P :=
    (mul_le_mul_of_nonneg_left hp.1 hc.le).trans_lt (mul_lt_of_lt_one_left hP hc')
  have hv : (c • target s) Coord.q < Q :=
    (mul_le_mul_of_nonneg_left hp.2 hc.le).trans_lt (mul_lt_of_lt_one_left hQ hc')
  let U := {z : Stats | z .p < P ∧ z .q < Q ∧ dist z (target s) < ε}
  have ho : IsOpen U := by
    change IsOpen ({z : Stats | z .p < P} ∩ ({z : Stats | z .q < Q} ∩ Metric.ball (target s) ε))
    exact (isOpen_lt (continuous_apply Coord.p) continuous_const).inter
      ((isOpen_lt (continuous_apply Coord.q) continuous_const).inter Metric.isOpen_ball)
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hm U ho ⟨hu, hv, he⟩
  exact ⟨z, hz', hz⟩

/-- All ten statistics approach their averages, and the two powers are
strictly below the budgets. The public frequency of every position is
`1 / m`, independent of the block length at that position. -/
theorem approximate_full (hs : s ∈ laws a b d) (hp : Feasible s P Q)
    (hP : 0 < P) (hQ : 0 < Q) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m → State d,
      (∑ i, (f i).x.power) / m < P ∧ (∑ i, (f i).y.power) / m < Q ∧
      |(∑ i, (f i).x.power) / m - ∫ ω, s.p ω ∂s.μ| < ε ∧
      |(∑ i, (f i).y.power) / m - ∫ ω, s.q ω ∂s.μ| < ε ∧
      Close (meanRows a b f) (average s) ε := by
  obtain ⟨_, ⟨m, hm, f, rfl⟩, hx, hy, hd⟩ := strict_point hs hp hP hQ hε
  have he (i : Coord) := (dist_le_pi_dist _ _ i).trans_lt hd
  simp only [mean, Fintype.card_fin, Real.dist_eq] at he hx hy
  exact ⟨m, hm, f, hx, hy, he .p, he .q, he .a₁, he .b₁, he .c₁, he .d₁,
    he .a₂, he .b₂, he .c₂, he .d₂⟩

/-- The version used to concatenate the finite letters. -/
theorem approximate (hs : s ∈ laws a b d) (hp : Feasible s P Q)
    (hP : 0 < P) (hQ : 0 < Q) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m → State d,
      (∑ i, (f i).x.power) / m < P ∧ (∑ i, (f i).y.power) / m < Q ∧
        Close (meanRows a b f) (average s) ε := by
  obtain ⟨m, hm, f, hx, hy, _, _, hr⟩ := approximate_full hs hp hP hQ hε
  exact ⟨m, hm, f, hx, hy, hr⟩

end Letters.Schedule

