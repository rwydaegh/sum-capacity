import Letters.Sender
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Exact finite time sharing. The ten joint statistics of a public schedule
are integrated in a finite-dimensional space. Their mean lies in the convex
hull of the admissible values, even when that hull is not closed. -/

noncomputable section

namespace Letters.ScheduleExact

open MeasureTheory Averaging Channel

section Barycenter

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In the smallest subspace carrying a centered distribution, a supporting
functional through zero would vanish almost surely, hence everywhere. -/
private theorem centered {Y : Ω → E} {B : Set E} (hb : Convex ℝ B)
    (hm : ∀ᵐ ω ∂μ, Y ω ∈ B) (hi : Integrable Y μ) (hz : (∫ ω, Y ω ∂μ) = 0)
    (hfull : ∀ p : Submodule ℝ E, (∀ᵐ ω ∂μ, Y ω ∈ p) → p = ⊤) :
    (0 : E) ∈ B := by
  let A := affineSpan ℝ B
  have hA : ∀ᵐ ω ∂μ, Y ω ∈ A := hm.mono fun _ hw => subset_affineSpan ℝ B hw
  have h0 : (0 : E) ∈ A := by
    rw [← hz]
    exact A.convex.integral_mem A.isClosed_of_finiteDimensional hA hi
  have he : A.direction.toAffineSubspace = A :=
    AffineSubspace.direction_eq_self_iff_zero_mem.mpr h0
  have hd : A.direction = ⊤ := hfull _ (by
    change ∀ᵐ ω ∂μ, Y ω ∈ A.direction.toAffineSubspace
    rwa [he])
  have hspan : affineSpan ℝ B = ⊤ := by
    change A = ⊤
    rw [← he, hd]
    ext
    simp
  have hInt := hb.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  by_contra hn
  obtain ⟨f, hf, hbound⟩ := geometric_hahn_banach_of_nonempty_interior_point hb
    (show (0 : E) ∉ interior B from fun h => hn (interior_subset h)) hInt
  have hh : (fun ω => f (Y ω)) ≤ᵐ[μ] 0 := by
    filter_upwards [hm] with ω hw
    simpa only [map_zero, Pi.zero_apply] using hbound _ hw
  have hf0 : (fun ω => f (Y ω)) =ᵐ[μ] 0 := by
    refine (integral_eq_iff_of_ae_le (f.integrable_comp hi) (integrable_const 0) hh).mp ?_
    rw [f.integral_comp_comm hi, hz, map_zero]
    simp
  have hk : f.ker = ⊤ := hfull _ (hf0.mono fun _ hw => hw)
  apply hf
  ext x
  have hx : x ∈ f.ker := by rw [hk]; trivial
  exact hx

/-- Finite-dimensional integrable random vectors taking values almost
surely in a convex set have mean in that set, without a closedness hypothesis. -/
theorem integral_mem {X : Ω → E} {S : Set E} (hs : Convex ℝ S)
    (hm : ∀ᵐ ω ∂μ, X ω ∈ S) (hi : Integrable X μ) : (∫ ω, X ω ∂μ) ∈ S := by
  classical
  let m := ∫ ω, X ω ∂μ
  let Z := fun ω => X ω - m
  have hiZ : Integrable Z μ := hi.sub (integrable_const m)
  have hz : (∫ ω, Z ω ∂μ) = 0 := by
    unfold Z
    rw [integral_sub hi (integrable_const m)]
    simp [m]
  let good := fun n : ℕ => ∃ p : Submodule ℝ E,
    Module.finrank ℝ p = n ∧ ∀ᵐ ω ∂μ, Z ω ∈ p
  have hex : ∃ n, good n := ⟨_, ⊤, rfl, ae_of_all _ fun _ => trivial⟩
  obtain ⟨U, hu, hZ⟩ := Nat.find_spec hex
  have hmin : ∀ T : Submodule ℝ E, (∀ᵐ ω ∂μ, Z ω ∈ T) →
      Module.finrank ℝ U ≤ Module.finrank ℝ T :=
    fun T h => hu.trans_le (Nat.find_min' hex ⟨T, rfl, h⟩)
  obtain ⟨L, hL⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let π := L.toContinuousLinearMap
  let Y := fun ω => π (Z ω)
  have hY : ∀ᵐ ω ∂μ, (Y ω : E) = Z ω := by
    filter_upwards [hZ] with ω hw
    exact congrArg U.subtype (LinearMap.congr_fun hL ⟨Z ω, hw⟩)
  have hfull : ∀ T : Submodule ℝ U, (∀ᵐ ω ∂μ, Y ω ∈ T) → T = ⊤ := by
    intro T hT
    have hmap : ∀ᵐ ω ∂μ, Z ω ∈ T.map U.subtype := by
      filter_upwards [hT, hY] with ω ht hy
      exact ⟨Y ω, ht, hy⟩
    exact Submodule.eq_top_of_finrank_eq
      (T.finrank_le.antisymm ((hmin _ hmap).trans (Submodule.finrank_map_le _ _)))
  let B := {u : U | (u : E) + m ∈ S}
  have hb : Convex ℝ B := by
    intro u hu' v hv a b ha hb' hab
    have h := hs (show (u : E) + m ∈ S from hu') (show (v : E) + m ∈ S from hv) ha hb' hab
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at h
    exact h
  have hmB : ∀ᵐ ω ∂μ, Y ω ∈ B := by
    filter_upwards [hY, hm] with ω hy hw
    change (Y ω : E) + m ∈ S
    rwa [hy, show Z ω = X ω - m from rfl, sub_add_cancel]
  have hzY : (∫ ω, Y ω ∂μ) = 0 := by
    rw [show (∫ ω, Y ω ∂μ) = π (∫ ω, Z ω ∂μ) from π.integral_comp_comm hiZ, hz, map_zero]
  simpa [B, m] using centered hb hmB (π.integrable_comp hiZ) hzY hfull

end Barycenter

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

universe u

private def sample (s : Scheme.{u}) (ω : s.Ω) := pack (s.p ω) (s.q ω) (s.x ω)

private theorem sample_int (s : Scheme.{u}) (i : Coord) :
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

private def target (s : Scheme.{u}) :=
  pack (∫ ω, s.p ω ∂s.μ) (∫ ω, s.q ω ∂s.μ) (average s)

private theorem target_eq (s : Scheme.{u}) : target s = ∫ ω, sample s ω ∂s.μ := by
  funext i
  rw [eval_integral (sample_int s)]
  cases i <;> rfl

private def schedule (s : Scheme.{u}) {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Entropy.Law ι) (f : ι → s.Ω) : Scheme.{0} where
  Ω := ι
  μ := p.dist
  x := s.x ∘ f
  p := s.p ∘ f
  q := s.q ∘ f
  int_p := Integrable.of_finite
  int_q := Integrable.of_finite
  int_a₁ := Integrable.of_finite
  int_b₁ := Integrable.of_finite
  int_c₁ := Integrable.of_finite
  int_d₁ := Integrable.of_finite
  int_a₂ := Integrable.of_finite
  int_b₂ := Integrable.of_finite
  int_c₂ := Integrable.of_finite
  int_d₂ := Integrable.of_finite

/-- Select at most eleven public states from any full-measure set. The weights
are arbitrary real probabilities and preserve both power budgets and all
eight decoding inequalities exactly, including their boundary points. -/
theorem finite_representation (s : Scheme.{u}) {G : Set s.Ω} (hG : ∀ᵐ ω ∂s.μ, ω ∈ G) :
    ∃ t : Scheme.{0}, Finite t.Ω ∧ MeasurableSingletonClass t.Ω ∧ Nat.card t.Ω ≤ 11 ∧
      (∀ i, ∃ ω ∈ G, t.x i = s.x ω ∧ t.p i = s.p ω ∧ t.q i = s.q ω) ∧
      average t = average s ∧ (∫ i, t.p i ∂t.μ) = (∫ ω, s.p ω ∂s.μ) ∧
      (∫ i, t.q i ∂t.μ) = (∫ ω, s.q ω ∂s.μ) := by
  classical
  have hm : target s ∈ convexHull ℝ (sample s '' G) := by
    rw [target_eq]
    refine integral_mem (convex_convexHull _ _) ?_ (Integrable.of_eval (sample_int s))
    exact hG.mono fun ω hw => subset_convexHull ℝ _ ⟨ω, hw, rfl⟩
  obtain ⟨ι, hι, z, w, hz, hind, hw, hw1, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have hf : ∀ i, ∃ ω ∈ G, sample s ω = z i := fun i => hz (Set.mem_range_self i)
  choose f hfg hfz using hf
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let p : Entropy.Law ι := ⟨w, fun i => (hw i).le, hw1⟩
  let t := schedule s p f
  have ht : target t = target s := by
    rw [target_eq t]
    change (∫ i, sample s (f i) ∂p.dist) = target s
    rw [p.integral_dist]
    simp_rw [hfz]
    exact he
  refine ⟨t, inferInstanceAs (Finite ι), inferInstanceAs (MeasurableSingletonClass ι), ?_,
    fun i => ⟨f i, hfg i, rfl, rfl, rfl⟩, ?_, congrFun ht .p, congrFun ht .q⟩
  · change Nat.card ι ≤ 11
    rw [Nat.card_eq_fintype_card]
    have hc : Module.finrank ℝ Stats = 10 := by
      rw [Module.finrank_pi]
      decide
    exact hind.card_le_finrank_succ.trans (Nat.add_le_add_right
      ((Submodule.finrank_le _).trans hc.le) 1)
  · unfold Averaging.average
    congr 1
    · exact congrFun ht .a₁
    · exact congrFun ht .b₁
    · exact congrFun ht .c₁
    · exact congrFun ht .d₁
    · exact congrFun ht .a₂
    · exact congrFun ht .b₂
    · exact congrFun ht .c₂
    · exact congrFun ht .d₂

/-- A channel schedule can use a finite public alphabet without changing
the admissible lengths, average rows, or consumed powers. -/
theorem reduce {a b : ℝ} {d : ℕ} {s : Scheme.{0}} (hs : s ∈ laws a b d) :
    ∃ t ∈ laws a b d, Finite t.Ω ∧ MeasurableSingletonClass t.Ω ∧
      average t = average s ∧ (∫ i, t.p i ∂t.μ) = (∫ ω, s.p ω ∂s.μ) ∧
      (∫ i, t.q i ∂t.μ) = (∫ ω, s.q ω ∂s.μ) := by
  let G := {ω : s.Ω | ∃ n : ℕ, 0 < n ∧ n ≤ d ∧ ∃ x y : Input n,
    s.x ω = rows a b x y ∧ s.p ω = x.power ∧ s.q ω = y.power}
  obtain ⟨t, ht, hm, _, hf, ha⟩ := finite_representation s (G := G) hs
  refine ⟨t, ?_, ht, hm, ha⟩
  apply ae_of_all
  intro i
  obtain ⟨ω, hω, hx, hp, hq⟩ := hf i
  obtain ⟨n, hn, hd, x, y, hr, hp', hq'⟩ := hω
  exact ⟨n, hn, hd, x, y, hx.trans hr, hp.trans hp', hq.trans hq'⟩

end Letters.ScheduleExact
