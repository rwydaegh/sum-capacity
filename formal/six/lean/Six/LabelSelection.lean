import Six.LabelOptimal

/-! Measurable maximization for a conditional finite prior.
First maximize the payoff in each fibre of the barycentre. To choose
a maximizer measurably, fix its finitely many coordinates in order,
each time maximizing one coordinate over the remaining compact fibre.
-/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy Finset
open Letters.FiniteLabels (laws)

variable {Ω : Type*} [MeasurableSpace Ω]

section Selection

variable {Y W : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
    {F : Y → W} {z : Ω → W}

/-- The maximum is measurable even if the maximizing point has
only been chosen by classical choice. -/
theorem measurable_fiber_max (hF : Continuous F) (hz : Measurable z)
    (hex : ∀ ω, ∃ y, F y = z ω) {g : Y → ℝ} (hg : Continuous g) :
    ∃ y : Ω → Y, (∀ ω, F (y ω) = z ω) ∧ Measurable (fun ω => g (y ω)) ∧
      ∀ ω b, F b = z ω → g b ≤ g (y ω) := by
  have ha (ω : Ω) : ∃ a : Y, F a = z ω ∧ ∀ b, F b = z ω → g b ≤ g a := by
    have hc : IsCompact {a | F a = z ω} := (isClosed_eq hF continuous_const).isCompact
    obtain ⟨a, ha, hmax⟩ := hc.exists_isMaxOn (hex ω) hg.continuousOn
    exact ⟨a, ha, fun _ hb => hmax hb⟩
  choose y hy hm using ha
  refine ⟨y, hy, measurable_of_Ici fun r => ?_, hm⟩
  have he : (fun ω => g (y ω)) ⁻¹' Set.Ici r =
      z ⁻¹' (F '' (g ⁻¹' Set.Ici r)) := by
    ext ω
    constructor
    · exact fun h => ⟨y ω, h, hy ω⟩
    · rintro ⟨b, hb, h⟩
      exact le_trans hb (hm ω b h)
  rw [he]
  exact hz ((isClosed_Ici.preimage hg).isCompact.image hF).measurableSet


theorem measurable_fiber_coordinates {κ : Type} (hF : Continuous F) (hz : Measurable z)
    (hex : ∀ ω, ∃ y, F y = z ω) (π : κ → Y → ℝ) (hπ : ∀ k, Continuous (π k))
    (S : Finset κ) :
    ∃ y : Ω → Y, (∀ ω, F (y ω) = z ω) ∧ ∀ k ∈ S, Measurable (fun ω => π k (y ω)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    choose y hy using hex
    exact ⟨y, hy, by simp⟩
  | @insert k S _ ih =>
    obtain ⟨y, hy, hm⟩ := ih
    let G (b : Y) := (F b, fun i : S => π i b)
    let w (ω : Ω) := (z ω, fun i : S => π i (y ω))
    have hg : Continuous G := hF.prodMk (continuous_pi fun i => hπ i)
    have hw : Measurable w := hz.prodMk (Measurable.of_eval fun i : S => hm i i.property)
    have he (ω : Ω) : ∃ b, G b = w ω := ⟨y ω, Prod.ext (hy ω) rfl⟩
    obtain ⟨u, hu, hm', -⟩ := measurable_fiber_max hg hw he (hπ k)
    refine ⟨u, fun ω => congrArg Prod.fst (hu ω), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hm'
    · have h : (fun ω => π i (u ω)) = (fun ω => π i (y ω)) :=
        funext fun ω => congrFun (congrArg Prod.snd (hu ω)) ⟨i, hi⟩
      rw [h]
      exact hm i hi

end Selection

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] {p : Law ι}

theorem Split.pad (s : Split p α) (e : α ↪ β) :
    ∃ u : Split p β, ∀ f, u.avg f = s.avg f := by
  classical
  let w := Function.extend e s.weight.prob (0 : β → ℝ)
  let q := Function.extend e s.post (fun _ => p)
  have hz (b : β) (hb : b ∉ Set.range e) : w b = 0 :=
    Function.extend_apply' _ _ _ hb
  have hw (b : β) : 0 ≤ w b := by
    by_cases h : b ∈ Set.range e
    · obtain ⟨a, rfl⟩ := h
      rw [show w (e a) = s.weight.prob a from e.injective.extend_apply _ _ _]
      exact s.weight.nonneg a
    · exact (hz b h).ge
  have hw1 : ∑ b, w b = 1 :=
    (Fintype.sum_of_injective e e.injective s.weight.prob w hz
      (fun a => (e.injective.extend_apply _ _ a).symm)).symm.trans s.weight.total
  have havg (f : (ι → ℝ) → ℝ) :
      ∑ b, w b * f (q b).prob = s.avg f := by
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro b hb
      rw [hz b hb, zero_mul]
    · intro a
      simp only [w, q, e.injective.extend_apply]
  refine ⟨⟨⟨w, hw, hw1⟩, q, ?_⟩, havg⟩
  exact fun i => (havg (· i)).trans (s.mix i)

private abbrev Table (ι α : Type) [Fintype ι] [Fintype α] :=
  (laws α) × (α → laws ι)

private def table (s : Split p α) : Table ι α :=
  (⟨s.weight.prob, s.weight.nonneg, s.weight.total⟩,
    fun a => ⟨(s.post a).prob, (s.post a).nonneg, (s.post a).total⟩)

private def bary (u : Table ι α) (i : ι) : ℝ :=
  ∑ a, u.1.val a * (u.2 a).val i

private def value (f : (ι → ℝ) → ℝ) (u : Table ι α) :=
  ∑ a, u.1.val a * f (u.2 a).val

private def makeSplit (u : Table ι α) (hu : bary u = p.prob) : Split p α where
  weight := ⟨u.1.val, u.1.property.1, u.1.property.2⟩
  post a := ⟨(u.2 a).val, (u.2 a).property.1, (u.2 a).property.2⟩
  mix i := congrFun hu i

private theorem cont_weight (a : α) : Continuous (fun u : Table ι α => u.1.val a) :=
  (continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)

private theorem cont_post (a : α) : Continuous (fun u : Table ι α => (u.2 a).val) :=
  continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd)

private theorem cont_bary : Continuous (bary (α := α) (ι := ι)) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun a _ => ?_
  exact (cont_weight a).mul ((continuous_apply i).comp (cont_post a))

private theorem cont_value {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (laws ι)) :
    Continuous (value (α := α) f) := by
  refine continuous_finsetSum _ fun a _ => (cont_weight a).mul ?_
  exact hf.comp_continuous (cont_post a) (fun u => (u.2 a).property)

private def coord : α ⊕ (α × ι) → Table ι α → ℝ
  | .inl a => fun u => u.1.val a
  | .inr (a,i) => fun u => (u.2 a).val i

private theorem cont_coord (k : α ⊕ (α × ι)) : Continuous (coord k) := by
  rcases k with a | ⟨a,i⟩
  · exact cont_weight a
  · exact (continuous_apply i).comp (cont_post a)

/-- Measurable maximization for every continuous posterior payoff.
The same alphabet can be used for all priors, at the cost of allowing
zero probability labels. -/
theorem measurable_best_posterior (α : Type) [Fintype α]
    (hsize : Fintype.card ι + 1 ≤ Fintype.card α)
    (p : Ω → Law ι) (hp : Measurable (fun ω => (p ω).prob))
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (laws ι)) :
    ∃ s : ∀ ω, Split (p ω) α,
      Measurable (fun ω => (s ω).weight.prob) ∧
      Measurable (fun ω a => ((s ω).post a).prob) ∧
      ∀ ω {β : Type} [Fintype β] (t : Split (p ω) β), t.avg f ≤ (s ω).avg f := by
  classical
  let : CompactSpace (laws α) := isCompact_iff_compactSpace.mp (compact_laws _)
  let : CompactSpace (laws ι) := isCompact_iff_compactSpace.mp (compact_laws _)
  have he (ω : Ω) : ∃ u : Table ι α, bary u = (p ω).prob := by
    obtain ⟨γ, _, t, hc, -, -⟩ := exists_best_posterior (p ω) hf
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hc.trans hsize)
    obtain ⟨s, -⟩ := t.pad e
    exact ⟨table s, funext s.mix⟩
  obtain ⟨y, hy, hm, hmax⟩ := measurable_fiber_max cont_bary hp he (cont_value hf)
  let F (u : Table ι α) := (bary u, value f u)
  let z (ω : Ω) := ((p ω).prob, value f (y ω))
  have hF : Continuous F := cont_bary.prodMk (cont_value hf)
  have hz : Measurable z := hp.prodMk hm
  have hex (ω : Ω) : ∃ u, F u = z ω := ⟨y ω, Prod.ext (hy ω) rfl⟩
  obtain ⟨u, hu, hmeas⟩ := measurable_fiber_coordinates hF hz hex coord cont_coord univ
  let s (ω : Ω) : Split (p ω) α := makeSplit (u ω) (congrArg Prod.fst (hu ω))
  refine ⟨s, Measurable.of_eval (fun a => hmeas (.inl a) (mem_univ _)),
    Measurable.of_eval (fun a => Measurable.of_eval (fun i =>
      hmeas (.inr (a,i)) (mem_univ _))), ?_⟩
  intro ω β _ t
  obtain ⟨γ, _, s₀, hc, -, hbest⟩ := exists_best_posterior (p ω) hf
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hc.trans hsize)
  obtain ⟨s₁, hs₁⟩ := s₀.pad e
  calc
    t.avg f ≤ s₀.avg f := hbest _ (t.avg_mem f)
    _ = s₁.avg f := (hs₁ f).symm
    _ ≤ value f (y ω) := hmax ω (table s₁) (funext s₁.mix)
    _ = (s ω).avg f := (congrArg Prod.snd (hu ω)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_measurable_optimal (x : ι → E) (c : ℝ)
    (p : Ω → Law ι) (hp : Measurable (fun ω => (p ω).prob)) :
    ∃ s : ∀ ω, Split (p ω) (Fin (Fintype.card ι + 1)),
      Measurable (fun ω => (s ω).weight.prob) ∧
      Measurable (fun ω a => ((s ω).post a).prob) ∧
      (∀ ω, (s ω).Optimal x c) ∧
      ∀ ω a, 0 < (s ω).weight.prob a → NoGain x c ((s ω).post a) := by
  obtain ⟨s, hw, hq, h⟩ := measurable_best_posterior (Fin (Fintype.card ι + 1))
    (by simp) p hp (continuousOn_payoff x c)
  have hopt (ω : Ω) : (s ω).Optimal x c := by
    rw [(s ω).optimal_iff x c]
    intro β _ t
    exact h ω t
  exact ⟨s, hw, hq, hopt, fun ω _ ha => Split.Optimal.noGain (hopt ω) ha⟩

end Six.Label
