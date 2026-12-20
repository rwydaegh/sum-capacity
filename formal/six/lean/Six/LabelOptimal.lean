import Six.Label
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Compact maximization of the information retained about a label.
For an alphabet of size d, add the scalar posterior payoff to each
coordinate of the posterior law. Since each law sums to one, this
encodes the graph in d dimensions. Carathéodory gives d+1 labels.
-/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy Finset
open Letters.FiniteLabels (laws)

variable {ι : Type} [Fintype ι]

theorem compact_laws (ι : Type) [Fintype ι] : IsCompact (laws ι) := by
  have hc : IsClosed (laws ι) := by
    unfold laws
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_eq (by fun_prop) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) hc ?_
  intro p hp
  refine ⟨hp.1, fun i => ?_⟩
  exact (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

private def combo (A : Set (ι → ℝ)) (n : ℕ)
    (w : (laws (Fin n)) × (Fin n → A)) : ι → ℝ :=
  ∑ a, w.1.val a • (w.2 a).val

private theorem card_bound {α : Type} [Fintype α] {z : α → (ι → ℝ)}
    (hi : AffineIndependent ℝ z) : Fintype.card α ≤ Fintype.card ι + 1 := by
  have hc := hi.card_le_finrank_succ
  exact hc.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans
    (Module.finrank_pi ℝ).le) 1)

theorem compact_hull {A : Set (ι → ℝ)} (hA : IsCompact A) :
    IsCompact (convexHull ℝ A) := by
  classical
  have he : convexHull ℝ A = ⋃ n ∈ Set.Iic (Fintype.card ι + 1), Set.range (combo A n) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_range]
    constructor
    · intro hx
      obtain ⟨α, _, z, w, hz, hi, hw, hw1, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin α).symm
      refine ⟨Fintype.card α, card_bound hi, (⟨fun i => w (e i), fun i => (hw _).le,
        (Equiv.sum_comp e w).trans hw1⟩,
        fun i => ⟨z (e i), hz (Set.mem_range_self _)⟩), ?_⟩
      exact (Equiv.sum_comp e (fun i => w i • z i)).trans he
    · rintro ⟨n, -, ⟨w,z⟩, rfl⟩
      exact (convex_convexHull ℝ A).sum_mem (w := w.val) (z := fun a => (z a).val)
        (fun i _ => w.property.1 i) w.property.2
        (fun a _ => subset_convexHull ℝ A (z a).property)
  rw [he]
  refine (Set.finite_Iic _).isCompact_biUnion fun n _ => ?_
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : CompactSpace (laws (Fin n)) := isCompact_iff_compactSpace.mp (compact_laws _)
  apply isCompact_range
  unfold combo
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

variable {α : Type} [Fintype α] {p : Law ι}

def Split.avg (s : Split p α) (f : (ι → ℝ) → ℝ) : ℝ :=
  ∑ a, s.weight.prob a * f (s.post a).prob

def point (p : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => p i + t

def hull (f : (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  convexHull ℝ ((fun q => point q (f q)) '' laws ι)

theorem hull_compact {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (laws ι)) :
    IsCompact (hull f) := by
  apply compact_hull
  apply (compact_laws ι).image_of_continuousOn
  exact continuousOn_pi.mpr fun i => (continuous_apply i).continuousOn.add hf

theorem point_mem (p : Law ι) (f : (ι → ℝ) → ℝ) :
    point p.prob (f p.prob) ∈ hull f :=
  subset_convexHull ℝ _ ⟨p.prob, ⟨p.nonneg, p.total⟩, rfl⟩

theorem Split.avg_mem (s : Split p α) (f : (ι → ℝ) → ℝ) :
    point p.prob (s.avg f) ∈ hull f := by
  have h := (convex_convexHull ℝ ((fun q => point q (f q)) '' laws ι)).sum_mem
    (w := s.weight.prob) (z := fun a => point (s.post a).prob (f (s.post a).prob))
    (fun a _ => s.weight.nonneg a) s.weight.total (fun a _ => point_mem (s.post a) f)
  unfold hull
  convert h using 1
  funext i
  simp only [point, avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, s.mix]

theorem nonempty_of_law (p : Law ι) : Nonempty ι := by
  by_contra! h
  have hp := p.total
  simp at hp

/-- The common offset is unique since the original coordinates sum to one. -/
theorem split_of_point_mem {f : (ι → ℝ) → ℝ} {t : ℝ} (hm : point p.prob t ∈ hull f) :
    ∃ (α : Type) (_ : Fintype α) (s : Split p α),
      Fintype.card α ≤ Fintype.card ι + 1 ∧ (∀ a, 0 < s.weight.prob a) ∧ s.avg f = t := by
  classical
  let : Nonempty ι := nonempty_of_law p
  obtain ⟨α, _, z, w, hz, hi, hw, hw1, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have hq : ∀ a, ∃ q ∈ laws ι, point q (f q) = z a :=
    fun a => hz (Set.mem_range_self a)
  choose q hq hqz using hq
  let post (a : α) : Law ι := ⟨q a, (hq a).1, (hq a).2⟩
  let wlaw : Law α := ⟨w, fun a => (hw a).le, hw1⟩
  have hcoord (i : ι) :
      ∑ a, w a * q a i + ∑ a, w a * f (q a) = p.prob i + t := by
    have hu := congrFun he i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hqz, point, mul_add,
      sum_add_distrib] at hu
    exact hu
  have hsum : ∑ a, w a * f (q a) = t := by
    have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => hcoord i)
    rw [sum_add_distrib, sum_add_distrib, sum_comm] at h
    simp only [← mul_sum, fun a => (hq a).2, mul_one, hw1, p.total, sum_const,
      card_univ, nsmul_eq_mul] at h
    exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := ι) :
      (Fintype.card ι : ℝ) ≠ 0) (add_left_cancel h)
  have hmix (i : ι) : ∑ a, w a * q a i = p.prob i := by
    exact add_right_cancel ((hcoord i).trans (congrArg (p.prob i + ·) hsum.symm))
  exact ⟨α, inferInstance, ⟨wlaw, post, hmix⟩, card_bound hi, hw, hsum⟩

/-- The section of the convex hull above a fixed law is compact. -/
theorem compact_above (p : Law ι) {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (laws ι)) :
    IsCompact {t | point p.prob t ∈ hull f} := by
  classical
  obtain ⟨i⟩ := nonempty_of_law p
  let h (z : ι → ℝ) := z i - p.prob i
  have hcont : Continuous h := (continuous_apply i).sub continuous_const
  have hclosed : IsClosed {z | point p.prob (h z) = z} := by
    refine isClosed_eq (continuous_pi fun j => ?_) continuous_id
    exact continuous_const.add hcont
  have he : {t | point p.prob t ∈ hull f} =
      h '' (hull f ∩ {z | point p.prob (h z) = z}) := by
    ext t
    constructor
    · intro ht
      have hh : h (point p.prob t) = t := by simp [h, point]
      exact ⟨_, ⟨ht, congrArg (point p.prob) hh⟩, hh⟩
    · rintro ⟨z, ⟨hz, hze⟩, rfl⟩
      change point p.prob (h z) ∈ hull f
      rwa [show point p.prob (h z) = z from hze]
  rw [he]
  exact ((hull_compact hf).inter_right hclosed).image hcont

theorem exists_best_posterior (p : Law ι) {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (laws ι)) :
    ∃ (α : Type) (_ : Fintype α) (s : Split p α),
      Fintype.card α ≤ Fintype.card ι + 1 ∧ (∀ a, 0 < s.weight.prob a) ∧
      ∀ t, point p.prob t ∈ hull f → t ≤ s.avg f := by
  obtain ⟨t, ht, hmax⟩ := (compact_above p hf).exists_isMaxOn
    ⟨f p.prob, point_mem p f⟩ continuous_id.continuousOn
  obtain ⟨β, _, s, hc, hp, he⟩ := split_of_point_mem (p := p) (f := f) (t := t) ht
  exact ⟨β, inferInstance, s, hc, hp, fun _ hu => (hmax hu).trans_eq he.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def payoff (x : ι → E) (c : ℝ) (q : ι → ℝ) : ℝ :=
  (c - 1) * disc q - c * gaussian x q

theorem continuous_disc : Continuous (disc (ι := ι)) :=
  continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)

theorem continuousOn_payoff (x : ι → E) (c : ℝ) :
    ContinuousOn (payoff x c) (laws ι) :=
  (continuousOn_const.mul continuous_disc.continuousOn).sub
    (continuousOn_const.mul (FiniteLabels.continuousOn_entropy x))

theorem Split.objective (s : Split p α) (x : ι → E) (c : ℝ) :
    c * s.outputInfo x - (c - 1) * s.inputInfo =
      2 * (s.avg (payoff x c) - payoff x c p.prob) := by
  unfold outputInfo inputInfo avg payoff
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  simp_rw [mul_left_comm _ (c - 1), mul_left_comm _ c]
  ring

theorem Split.optimal_iff (s : Split p α) (x : ι → E) (c : ℝ) :
    s.Optimal x c ↔ ∀ {β : Type} [Fintype β] (t : Split p β),
      t.avg (payoff x c) ≤ s.avg (payoff x c) := by
  constructor
  · intro hs β _ t
    have h := hs t
    rw [t.objective, s.objective] at h
    linarith
  · intro hs β _ t
    rw [t.objective, s.objective]
    linarith [hs t]

/-- Dominance over the entire convex hull also covers competitors represented
by probability measures on the simplex. -/
theorem Split.Optimal.dominates {s : Split p α} {x : ι → E} {c : ℝ} (hs : s.Optimal x c)
    {t : ℝ} (ht : point p.prob t ∈ hull (payoff x c)) : t ≤ s.avg (payoff x c) := by
  obtain ⟨β, _, u, -, -, hu⟩ := split_of_point_mem ht
  exact hu.symm.trans_le ((s.optimal_iff x c).mp hs u)

/-- Replacing one class by a finer split changes only its contribution
to the mean payoff. The new point is still in the original convex hull. -/
theorem Split.refine_mem (s : Split p α) (a : α) {β : Type} [Fintype β]
    (t : Split (s.post a) β) (f : (ι → ℝ) → ℝ) :
    point p.prob (s.avg f + s.weight.prob a * (t.avg f - f (s.post a).prob)) ∈ hull f := by
  classical
  let v (k : α) := f (s.post k).prob + if k = a then t.avg f - f (s.post a).prob else 0
  have hv (k : α) : point (s.post k).prob (v k) ∈ hull f := by
    by_cases h : k = a
    · subst k
      simpa [v] using t.avg_mem f
    · simpa [v, h] using point_mem (s.post k) f
  have h := (convex_convexHull ℝ ((fun q => point q (f q)) '' laws ι)).sum_mem
    (w := s.weight.prob) (z := fun k => point (s.post k).prob (v k))
    (fun k _ => s.weight.nonneg k) s.weight.total (fun k _ => hv k)
  unfold hull
  convert h using 1
  funext i
  simp only [point, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, s.mix]
  simp [v, avg, mul_add, sum_add_distrib, mul_ite]

theorem Split.Optimal.noGain {s : Split p α} {x : ι → E} {c : ℝ}
    (hs : s.Optimal x c) {a : α} (ha : 0 < s.weight.prob a) :
    NoGain x c (s.post a) := by
  intro β _ t
  have h := hs.dominates (s.refine_mem a t (payoff x c))
  have hle : t.avg (payoff x c) ≤ payoff x c (s.post a).prob := by
    by_contra! hgt
    exact (not_lt_of_ge h) (lt_add_of_pos_right _ (mul_pos ha (sub_pos.mpr hgt)))
  linarith [t.objective x c]

/-- At most one more label than letters suffices. Every class has positive
mass and admits no improving refinement. -/
theorem exists_optimal_card (x : ι → E) (c : ℝ) (p : Law ι) :
    ∃ (α : Type) (_ : Fintype α) (s : Split p α),
      Fintype.card α ≤ Fintype.card ι + 1 ∧ s.Optimal x c ∧
      (∀ a, 0 < s.weight.prob a) ∧ (∀ a, NoGain x c (s.post a)) := by
  obtain ⟨β, _, s, hc, hp, hbest⟩ :=
    exists_best_posterior p (continuousOn_payoff x c)
  have ho : s.Optimal x c := by
    apply (s.optimal_iff x c).mpr
    intro γ _ t
    exact hbest _ (t.avg_mem _)
  exact ⟨β, inferInstance, s, hc, ho, hp, fun a => ho.noGain (hp a)⟩

theorem exists_optimal (x : ι → E) (c : ℝ) (p : Law ι) :
    ∃ (α : Type) (_ : Fintype α) (s : Split p α),
      s.Optimal x c ∧ (∀ a, 0 < s.weight.prob a) ∧ (∀ a, NoGain x c (s.post a)) := by
  obtain ⟨β, _, s, -, ho, hp, hn⟩ := exists_optimal_card x c p
  exact ⟨β, inferInstance, s, ho, hp, hn⟩

end Six.Label
