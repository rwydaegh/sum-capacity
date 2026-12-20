import Six.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-! Continuation of a compact graph of simple zeros. The local implicit
functions agree on a single neighborhood of the graph. This allows
successive solves with parameters, without assuming that more distant
solutions are unique. -/

noncomputable section

namespace Six.Implicit

open Filter Set
open scoped Topology ContDiff

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
/-- Around a compact graph, local uniqueness gives an open set in
which every fiber has at most one zero. -/
private theorem unique_near {s : Set E} {F : E × Y → Y} {a : E → Y}
    (hs : IsCompact s) (ha : ContinuousOn a s)
    (hl : ∀ x ∈ s, ∃ f : E → Y, ∀ᶠ p in 𝓝 (x, a x), F p = 0 → p.2 = f p.1) :
    ∃ U : Set (E × Y), IsOpen U ∧ (∀ x ∈ s, (x, a x) ∈ U) ∧
      ∀ x y z, (x, y) ∈ U → (x, z) ∈ U → F (x, y) = 0 → F (x, z) = 0 → y = z := by
  let G := (fun x => (x, a x)) '' s
  have hc : IsCompact G := hs.image_of_continuousOn (continuousOn_id.prodMk ha)
  let R : Set ((E × Y) × (E × Y)) :=
    {p | p.1.1 = p.2.1 → F p.1 = 0 → F p.2 = 0 → p.1.2 = p.2.2}
  have h : G ×ˢ G ⊆ interior R := by
    rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases hxy : x = y
    · subst y
      obtain ⟨f, hf⟩ := hl x hx
      filter_upwards [continuousAt_fst.tendsto.eventually hf,
        continuousAt_snd.tendsto.eventually hf] with p hp hq
      intro he hu hv
      exact (hp hu).trans ((congrArg f he).trans (hq hv).symm)
    · have hne : ∀ᶠ p : (E × Y) × (E × Y) in 𝓝 ((x, a x), (y, a y)), p.1.1 ≠ p.2.1 :=
        (continuousAt_fst.fst.ne_iff_eventually_ne continuousAt_snd.fst).mp hxy
      filter_upwards [hne] with p hp using fun h => (hp h).elim
  obtain ⟨U, V, hu, hv, hgu, hgv, huv⟩ := generalized_tube_lemma hc hc isOpen_interior h
  refine ⟨U ∩ V, hu.inter hv, ?_, ?_⟩
  · intro x hx
    have hg : (x, a x) ∈ G := ⟨x, hx, rfl⟩
    exact ⟨hgu hg, hgv hg⟩
  · intro x y z hy hz
    have hr : ((x, y), (x, z)) ∈ R := interior_subset (huv ⟨hy.1, hz.2⟩)
    exact hr rfl

private theorem invertible_scalar (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  have he (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro x
    change L ((L 1)⁻¹ * x) = x
    rw [he]
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    change (L 1)⁻¹ * L x = x
    rw [he x]
    field_simp

variable [CompleteSpace E] [CompleteSpace Y]

/-- A compact graph of regular zeros gives one function of all the
parameters. This also applies to vector equations. The order can be
any positive finite number or the analytic order. -/
theorem solve_system {n : ℕ∞ω} {s : Set E} {F : E × Y → Y} {a : E → Y}
    (hn : n ≠ 0) (hs : IsCompact s) (ha : ContinuousOn a s)
    (hz : ∀ x ∈ s, F (x, a x) = 0)
    (hF : ∀ x ∈ s, ContDiffAt ℝ n F (x, a x))
    (hd : ∀ x ∈ s, (fderiv ℝ F (x, a x) ∘L .inr ℝ E Y).IsInvertible)
    (hfin : n ≠ ∞ := by decide) :
    ∃ f : E → Y, Set.EqOn f a s ∧
      (∀ x ∈ s, ∀ᶠ u in 𝓝 x, ContDiffAt ℝ n f u ∧ F (u, f u) = 0) ∧
      (∀ x ∈ s, ∀ᶠ p in 𝓝 (x, a x), F p = 0 → p.2 = f p.1) := by
  classical
  have hl (x : E) (hx : x ∈ s) :
      ∃ g : E → Y, ∀ᶠ p in 𝓝 (x, a x), F p = 0 → p.2 = g p.1 := by
    refine ⟨(hF x hx).implicitFunction hn (hd x hx), ?_⟩
    filter_upwards [(hF x hx).eventually_apply_eq_iff_implicitFunction hn (hd x hx)] with p hp
    exact fun h => (hp.mp (h.trans (hz x hx).symm)).symm
  obtain ⟨U, hU, hG, hu⟩ := unique_near hs ha hl
  let root (x : E) (y : Y) := (x, y) ∈ U ∧ F (x, y) = 0
  let f (x : E) := if h : ∃ y, root x y then h.choose else 0
  have hf (x : E) (y : Y) (hy : root x y) : f x = y := by
    have hex : ∃ z, root x z := ⟨y, hy⟩
    rw [show f x = hex.choose from dite_eq_left hex]
    exact hu _ _ _ hex.choose_spec.1 hy.1 hex.choose_spec.2 hy.2
  refine ⟨f, fun x hx => hf x (a x) ⟨hG x hx, hz x hx⟩, ?_, ?_⟩
  · intro x hx
    let g := (hF x hx).implicitFunction hn (hd x hx)
    have hg : ContDiffAt ℝ n g x := (hF x hx).contDiffAt_implicitFunction hn (hd x hx)
    have he : F (x, a x) = 0 := hz x hx
    have hroot : ∀ᶠ u in 𝓝 x, F (u, g u) = 0 := by
      rw [← he]
      exact (hF x hx).eventually_apply_implicitFunction hn (hd x hx)
    have hmem : (x, g x) ∈ U := by
      rw [show g x = a x from (hF x hx).implicitFunction_apply_self hn (hd x hx)]
      exact hG x hx
    have hfg : f =ᶠ[𝓝 x] g := by
      have hi : ContinuousAt (fun u => (u, g u)) x := continuousAt_id.prodMk hg.continuousAt
      filter_upwards [hroot, hi (hU.mem_nhds hmem)] with u h₀ h₁ using hf u _ ⟨h₁, h₀⟩
    filter_upwards [hg.eventually hfin, hroot, eventually_eventually_nhds.mpr hfg] with u hu' h₀ h₁
    exact ⟨hu'.congr_of_eventuallyEq h₁, by rwa [h₁.self_of_nhds]⟩
  · intro x hx
    filter_upwards [hU.mem_nhds (hG x hx)] with p hp
    exact fun h => (hf _ _ ⟨hp, h⟩).symm

/-- A single scalar solve near a compact graph of simple zeros. The
derivative condition is needed only along the graph. -/
theorem solve {n : ℕ∞ω} {s : Set E} {F : E × ℝ → ℝ} {a : E → ℝ}
    (hn : n ≠ 0) (hs : IsCompact s) (ha : ContinuousOn a s)
    (hz : ∀ x ∈ s, F (x, a x) = 0)
    (hF : ∀ x ∈ s, ContDiffAt ℝ n F (x, a x))
    (hd : ∀ x ∈ s, deriv (fun y => F (x, y)) (a x) ≠ 0)
    (hfin : n ≠ ∞ := by decide) :
    ∃ f : E → ℝ, Set.EqOn f a s ∧
      (∀ x ∈ s, ∀ᶠ u in 𝓝 x, ContDiffAt ℝ n f u ∧ F (u, f u) = 0) ∧
      (∀ x ∈ s, ∀ᶠ p in 𝓝 (x, a x), F p = 0 → p.2 = f p.1) := by
  apply solve_system hn hs ha hz hF _ hfin
  intro x hx
  apply invertible_scalar
  have hp : HasDerivAt (fun y : ℝ => (x, y)) (0, 1) (a x) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have he : HasDerivAt (fun y => F (x, y)) (fderiv ℝ F (x, a x) (0, 1)) (a x) :=
    ((hF x hx).differentiableAt hn).hasFDerivAt.comp_hasDerivAt _ hp
  exact he.deriv ▸ hd x hx

/-- If an explicit formula solves the restricted equation, local
uniqueness identifies the implicit solution near the base point of
the restriction. This applies in particular to the zero-gain slice. -/
theorem pullback_eq {T A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [Zero B]
    {l : Filter T} {F : A × B → B} {f : A → B} {x : A} {y : B} {u : T → A} {v : T → B}
    (hu : ∀ᶠ p in 𝓝 (x, y), F p = 0 → p.2 = f p.1)
    (hx : Tendsto u l (𝓝 x)) (hy : Tendsto v l (𝓝 y))
    (hz : ∀ᶠ t in l, F (u t, v t) = 0) :
    (fun t => f (u t)) =ᶠ[l] v := by
  filter_upwards [(hx.prodMk_nhds hy).eventually hu, hz] with t ht he using (ht he).symm

/-- A common parameter neighborhood works over the entire compact base. -/
theorem uniform {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {x : A} {s : Set B} {P : A × B → Prop} (hs : IsCompact s)
    (h : ∀ y ∈ s, ∀ᶠ p in 𝓝 (x, y), P p) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ s, P (u, y) := by
  have he : {x} ×ˢ s ⊆ interior {p | P p} := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    change z = x at hz
    subst z
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U, V, hu, _, h₁, h₂, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior he
  filter_upwards [hu.mem_nhds (h₁ (mem_singleton x))] with u hu' y hy
  exact interior_subset (huv ⟨hu', h₂ hy⟩)

/-- The neighborhoods of a compact graph contain a common strip. For
the uniqueness conclusion of `solve`, the strip controls both the
perturbation of the parameters and that of the candidate zero. -/
theorem strip {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {s : Set A} {a : A → B} {P : A × B → Prop} (hs : IsCompact s)
    (ha : ContinuousOn a s) (h : ∀ x ∈ s, ∀ᶠ p in 𝓝 (x, a x), P p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ∀ u v, dist u x < ε → dist v (a x) < ε → P (u, v) := by
  let G := (fun x => (x, a x)) '' s
  have hc : IsCompact G := hs.image_of_continuousOn (continuousOn_id.prodMk ha)
  have he : G ⊆ interior {p | P p} := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨ε, hε, hsub⟩ := hc.exists_thickening_subset_open isOpen_interior he
  refine ⟨ε, hε, ?_⟩
  intro x hx u v hu hv
  have hm : (u, v) ∈ Metric.thickening ε G :=
    Metric.mem_thickening_iff.mpr ⟨(x, a x), ⟨x, hx, rfl⟩, max_lt hu hv⟩
  exact interior_subset (hsub hm)

end Six.Implicit
