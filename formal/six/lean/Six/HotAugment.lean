import Six.Basic
import Letters.JoinInput

/-! Independent heat increments for the two side coordinates and
the low block. A zero increment leaves that coordinate unchanged. -/

noncomputable section
namespace Six.HotAugment

open Letters.Channel GaussianInputs Concatenation MeasureTheory ProbabilityTheory

abbrev Z (m n l : ℕ) := (Space m × Space n) × Space l

variable {m n l : ℕ} (μ : Measure (Z m n l))
    {a b c a' b' c' : ℝ}

def ν (a b c : ℝ) : Measure (Z m n l) :=
  ((normal m a).prod (normal n b)).prod (normal l c)

instance noise_probability (a b c : ℝ) :
    IsProbabilityMeasure (ν (m := m) (n := n) (l := l) a b c) := by
  unfold ν
  infer_instance

def add (a b c : ℝ) : Measure (Z m n l) :=
  (μ.prod (ν a b c)).map (fun z => z.1 + z.2)

instance add_probability [IsProbabilityMeasure μ] (a b c : ℝ) :
    IsProbabilityMeasure (add μ a b c) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.add measurable_snd).aemeasurable).mpr inferInstance

theorem normal_zero (n : ℕ) : normal n 0 = Measure.dirac 0 := by
  simp only [normal, Real.sqrt_zero, zero_smul, Measure.map_const, measure_univ, one_smul]

theorem noise_zero : ν (m := m) (n := n) (l := l) 0 0 0 = Measure.dirac 0 := by
  rw [ν, normal_zero, normal_zero, normal_zero, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
  rfl

variable [SFinite μ]

theorem add_zero : add μ 0 0 0 = μ := by
  erw [add, noise_zero, Measure.prod_dirac, Measure.map_map
    (measurable_fst.add measurable_snd) (measurable_id.prodMk measurable_const)]
  change μ.map (fun x => x + 0) = μ
  simp only [_root_.add_zero, Measure.map_id']

theorem normal_add (n : ℕ) (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((normal n a).prod (normal n a')) (normal n (a+a')) := by
  have he : mix (n := n) 1 = fun z => z.1 + z.2 := by funext z; simp [mix]
  simpa only [he, one_pow, one_mul] using (mix_law (n := n) 1 ha ha')

theorem noise_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c') :
    MeasurePreserving (fun z : Z m n l × Z m n l => z.1 + z.2)
      ((ν a b c).prod (ν a' b' c')) (ν (a+a') (b+b') (c+c')) := by
  have hp := ((normal_add m ha ha').prod (normal_add n hb hb')).comp
    (regroup_law (normal m a) (normal n b) (normal m a') (normal n b'))
  exact (hp.prod (normal_add l hc hc')).comp (regroup_law _ _ _ _)

theorem add_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c') :
    add (add μ a b c) a' b' c' = add μ (a+a') (b+b') (c+c') := by
  have h := ((MeasurePreserving.id μ).prod (noise_add ha hb hc ha' hb' hc'
    (m := m) (n := n) (l := l))).comp (measurePreserving_prodAssoc μ _ _)
  have he := Measure.map_prod_map (μ.prod (ν a b c)) (ν a' b' c' : Measure (Z m n l))
    (measurable_fst.add measurable_snd) measurable_id
  rw [Measure.map_id] at he
  unfold add
  erw [he, Measure.map_map (measurable_fst.add measurable_snd)
    ((measurable_fst.add measurable_snd).prodMap measurable_id),
    ← h.map_eq, Measure.map_map (measurable_fst.add measurable_snd) h.measurable]
  congr 1
  funext z
  exact add_assoc z.1.1 z.1.2 z.2

private theorem from_noise {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    [SFinite ρ] {f : Ω → Z m n l} (h : MeasurePreserving f ρ (ν a b c)) :
    add μ a b c = (μ.prod ρ).map (fun z => z.1 + f z.2) := by
  have hp := (MeasurePreserving.id μ).prod h
  erw [add, ← hp.map_eq, Measure.map_map (measurable_fst.add measurable_snd) hp.measurable]
  rfl

/-- The extra unit of heat in the side-information comparison. -/
theorem add_fresh :
    add μ 1 1 0 =
      (μ.prod ((normal m 1).prod (normal n 1))).map (fun z => (z.1.1 + z.2,z.1.2)) := by
  have hp : MeasurePreserving (fun z : Space m × Space n => (z,(0 : Space l)))
      ((normal m 1).prod (normal n 1)) (ν 1 1 0) := by
    refine ⟨measurable_id.prodMk measurable_const,?_⟩
    rw [ν, normal_zero, Measure.prod_dirac]
  rw [from_noise μ hp]
  congr 1
  funext z
  exact Prod.ext rfl (_root_.add_zero _)

/-- The early pilot enters both outside coordinates. -/
theorem add_pilot (θ : ℝ) :
    add μ θ 0 θ = (μ.prod ((normal m θ).prod (normal l θ))).map
      (fun z => ((z.1.1.1 + z.2.1,z.1.1.2),z.1.2 + z.2.2)) := by
  have hp : MeasurePreserving (fun z : Space m => (z,(0 : Space n))) (normal m θ)
      ((normal m θ).prod (normal n 0)) := by
    refine ⟨measurable_id.prodMk measurable_const,?_⟩
    rw [normal_zero, Measure.prod_dirac]
  have h : MeasurePreserving (fun z : Space m × Space l => ((z.1,(0 : Space n)),z.2))
      ((normal m θ).prod (normal l θ)) (ν θ 0 θ) :=
    hp.prod (MeasurePreserving.id _)
  rw [from_noise μ h]
  congr 1
  funext z
  exact Prod.ext (Prod.ext rfl (_root_.add_zero _)) rfl

theorem add_middle (t : ℝ) :
    add μ 0 t 0 = (μ.prod (normal n t)).map
      (fun z => ((z.1.1.1,z.1.1.2 + z.2),z.1.2)) := by
  have h : MeasurePreserving (fun z : Space n => (((0 : Space m),z),(0 : Space l)))
      (normal n t) (ν 0 t 0) := by
    have h₁ : MeasurePreserving (fun z : Space n => ((0 : Space m),z)) (normal n t)
        ((normal m 0).prod (normal n t)) := by
      refine ⟨measurable_const.prodMk measurable_id,?_⟩
      rw [normal_zero, Measure.dirac_prod]
    have h₂ : MeasurePreserving (fun z : Space m × Space n => (z,(0 : Space l)))
        ((normal m 0).prod (normal n t)) (ν 0 t 0) := by
      refine ⟨measurable_id.prodMk measurable_const,?_⟩
      rw [ν, normal_zero l, Measure.prod_dirac]
    exact h₂.comp h₁
  rw [from_noise μ h]
  congr 1
  funext z
  exact Prod.ext (Prod.ext (_root_.add_zero _) rfl) (_root_.add_zero _)

end Six.HotAugment
