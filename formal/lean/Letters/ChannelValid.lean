import Letters.ChannelInfo

/-! The two common labels are independent before observing the output.
Dropping the other label is a data processing operation on the pair of
that label and the noisy vector. This gives the last bound required for
the common corner, first in a state and then after arbitrary averaging. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory InformationTheory Smoothed Averaging
open scoped ENNReal

section Labels

variable {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Space n} {J : Ω → U} {S : Ω → V}

theorem trivial_label (hX : Measurable X) (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    entropyGiven μ (fun _ => ()) X = entropy μ X := by
  have hm : Measurable (fun z : Ω × Space n => X z.1 + z.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have h := (labelled_klDiv (measurable_const (a := ())) hX hi).2
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod,
    Measure.map_map measurable_prodMk_left hm] at h
  simp only [Function.comp_def, klDiv_self, ENNReal.toReal_zero] at h
  exact sub_eq_zero.mp h.symm |>.symm

/-- Independence of the messages permits the other message to be
included among the observations in a data processing bound. -/
theorem independent_labels (hX : Measurable X) (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ)
    (hJ : Measurable J) (hS : Measurable S) (hind : IndepFun J S μ) :
    entropy μ X - entropyGiven μ J X ≤
      entropyGiven μ S X - entropyGiven μ (fun ω => (J ω, S ω)) X := by
  let γ := stdGaussian (Space n)
  let ρ := μ.prod γ
  let Y := fun z : Ω × Space n => X z.1 + z.2
  have hy : Measurable Y := (hX.comp measurable_fst).add measurable_snd
  have hj : Measurable (J ∘ Prod.fst : Ω × Space n → U) := hJ.comp measurable_fst
  have hs : Measurable (S ∘ Prod.fst : Ω × Space n → V) := hS.comp measurable_fst
  have : IsProbabilityMeasure (μ.map J) :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr inferInstance
  have he : ρ.map (fun z => (J z.1, S z.1)) = (μ.map J).prod (ρ.map (S ∘ Prod.fst)) := by
    change ρ.map ((fun ω => (J ω, S ω)) ∘ Prod.fst) = _
    rw [← Measure.map_map (hJ.prodMk hS) measurable_fst,
      ← Measure.map_map hS measurable_fst, show ρ.map Prod.fst = μ by
        rw [show ρ = μ.prod γ from rfl, Measure.map_fst_prod, measure_univ, one_smul]]
    exact hind.map_prod_eq_prod_map_map hJ.aemeasurable hS.aemeasurable
  have h := information_eq (hJ.prodMk hS) hX hi measurable_snd
  rw [show information ρ ((fun ω => (J ω, S ω)) ∘ Prod.fst) Y measurable_snd = _
    from information_index ρ hs hj hy he] at h
  rw [← (labelled_klDiv hJ hX hi).2]
  refine le_trans (ENNReal.toReal_mono h.1 ?_) h.2.le
  have hj' : Measurable (fun z : Ω × Space n => J z.1) := hj
  have hs' : Measurable (fun z : Ω × Space n => S z.1) := hs
  have hd := klDiv_map_le (ρ.map (fun z => (J z.1, S z.1, Y z)))
    ((μ.map J).prod (ρ.map (fun z => (S z.1, Y z))))
    (measurable_id.prodMap (measurable_snd (α := V) (β := Space n)))
  rw [Measure.map_map (measurable_id.prodMap measurable_snd) (hj'.prodMk (hs'.prodMk hy)), ← Measure.map_prod_map _ _
    measurable_id measurable_snd, Measure.map_id, Measure.map_map measurable_snd (hs'.prodMk hy)] at hd
  exact hd

end Labels

variable {n : ℕ}

private theorem combine {a b c d t : ℝ} (k : ℝ) (hk : 0 ≤ k) (h : d - c ≤ b - a) :
    k * (a - t) + k * (d - t) - k * (c - t) ≤ k * (b - t) := by
  linarith only [mul_le_mul_of_nonneg_left h hk]

private theorem label_bounds {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Space n}
    {J : Ω → U} {S : Ω → V} (hm : Measurable X) (he : Integrable (fun w => ‖X w‖ ^ 2) μ)
    (hj : Measurable J) (hs : Measurable S) (hind : IndepFun J S μ) :
    entropyGiven μ (fun w => (J w, S w)) X ≤ entropyGiven μ J X ∧
    entropyGiven μ J X ≤ entropyGiven μ (fun _ => ()) X ∧
    entropyGiven μ (fun _ => ()) X - entropyGiven μ J X ≤
      entropyGiven μ S X - entropyGiven μ (fun w => (J w, S w)) X := by
  have hac := entropyGiven_refinement (hj.prodMk hs) hm he measurable_fst
  have hcd := entropyGiven_refinement hj hm he (measurable_const (a := ()))
  simp only [Function.comp_def] at hac hcd
  have hb : entropyGiven μ (fun _ => ()) X - entropyGiven μ J X ≤
      entropyGiven μ S X - entropyGiven μ (fun w => (J w, S w)) X := by
    rw [trivial_label hm he]
    exact independent_labels hm he hj hs hind
  exact ⟨hac, hcd, hb⟩

theorem row_bounds (a : ℝ) (x y : Input n) :
    row a x y true true ≤ row a x y true false ∧
    row a x y true false ≤ row a x y false false ∧
    row a x y true true + row a x y false false - row a x y true false ≤ row a x y false true := by
  let μ := x.μ.prod y.μ
  let J := fun w : x.Ω × y.Ω => x.label w.1
  let S := fun w : x.Ω × y.Ω => y.label w.2
  let X := fun w : x.Ω × y.Ω => x.X w.1 + a • y.X w.2
  have hj : Measurable J := x.measurable_label.comp measurable_fst
  have hs : Measurable S := y.measurable_label.comp measurable_snd
  have hm : Measurable X := (x.measurable_X.comp measurable_fst).add
    ((y.measurable_X.comp measurable_snd).const_smul a)
  have he : Integrable (fun w => ‖X w‖ ^ 2) μ := signal_energy a x y
  have hind : IndepFun J S μ := indepFun_prod x.measurable_label y.measurable_label
  obtain ⟨hac, hcd, hb⟩ := label_bounds hm he hj hs hind
  simp only [row, output]
  have h : 0 ≤ 2 / (n : ℝ) := by positivity
  dsimp only [μ, J, S, X] at hac hcd hb
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub hac (le_refl (residual a x y))) h,
    mul_le_mul_of_nonneg_left (sub_le_sub hcd (le_refl (residual a x y))) h,
    combine (t := residual a x y) _ h hb⟩

theorem valid (a b : ℝ) (x y : Input n) : (rows a b x y).Valid := by
  obtain ⟨ha, hc, hb⟩ := row_bounds a x y
  obtain ⟨ha', hc', hb'⟩ := row_bounds b y x
  exact ⟨row_nonneg _ _ _ _ _, row_nonneg _ _ _ _ _, ha, ha', hc, hc', hb, hb'⟩

theorem average_valid (a b : ℝ) {d : ℕ} {s : Scheme.{0}} (hs : s ∈ laws a b d) :
    (average s).Valid := by
  have h : ∀ᵐ w ∂s.μ, (s.x w).Valid := by
    simp only [laws, Set.mem_ofPred_eq] at hs
    filter_upwards [hs] with w hw
    obtain ⟨_, _, _, x, y, he, _, _⟩ := hw
    rw [he]
    exact valid a b x y
  unfold Averaging.average
  constructor
  · exact integral_nonneg_of_ae (h.mono fun _ hw => hw.a₁_nonneg)
  · exact integral_nonneg_of_ae (h.mono fun _ hw => hw.a₂_nonneg)
  · exact integral_mono_ae s.int_a₁ s.int_c₁ (h.mono fun _ hw => hw.a₁_le_c₁)
  · exact integral_mono_ae s.int_a₂ s.int_c₂ (h.mono fun _ hw => hw.a₂_le_c₂)
  · exact integral_mono_ae s.int_c₁ s.int_d₁ (h.mono fun _ hw => hw.c₁_le_d₁)
  · exact integral_mono_ae s.int_c₂ s.int_d₂ (h.mono fun _ hw => hw.c₂_le_d₂)
  · have hi := s.int_a₁.fun_add s.int_d₁
    have hu := integral_mono_ae (hi.sub' s.int_c₁) s.int_b₁ (h.mono fun _ hw => hw.b₁_bound)
    rw [integral_sub hi s.int_c₁, integral_add s.int_a₁ s.int_d₁] at hu
    exact hu
  · have hi := s.int_a₂.fun_add s.int_d₂
    have hu := integral_mono_ae (hi.sub' s.int_c₂) s.int_b₂ (h.mono fun _ hw => hw.b₂_bound)
    rw [integral_sub hi s.int_c₂, integral_add s.int_a₂ s.int_d₂] at hu
    exact hu

theorem common_corner (a b : ℝ) {d : ℕ} {s : Scheme.{0}} (hs : s ∈ laws a b d)
    {P Q : ℝ} (hp : Feasible s P Q) (hST : (average s).S = (average s).T)
    (hTD : (average s).T = (average s).D) :
    ∃ z ∈ region (laws a b d) P Q, z.1 + z.2 = ((average s).S + (average s).T) / 4 := by
  obtain ⟨r, hr, he⟩ := Rows.common_corner (average_valid a b hs) hST hTD
  exact ⟨r.pair, ⟨s, hs, hp, r, hr, rfl⟩, r.pair_sum.trans he⟩

end Letters.Channel
