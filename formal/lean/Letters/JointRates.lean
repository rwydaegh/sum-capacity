import Letters.MarkedScheme
import Letters.ChannelInfo

/-! Conditional entropy gains from learning the uniform index in the
marked phase. The first receiver may remove the common Gaussian using
the label. The second may keep the full observation and label. -/
noncomputable section

namespace Letters.MarkedScheme
open MeasureTheory ProbabilityTheory InformationTheory Smoothed Real
open JointList IndexRate Scaling Comparison
open scoped ENNReal

section Index

variable {Ω W B ι : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace B]
    [MeasurableSpace ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : Ω → ι} {S : Ω → W} {u : Measure ι} [IsProbabilityMeasure u]
    {n : ℕ} {X : Ω → Space n} {F : W × Space n → B}

def reading (μ : Measure Ω) (J : Ω → ι) (S : Ω → W)
    (X : Ω → Space n) (F : W × Space n → B) :=
  (μ.prod (stdGaussian (Space n))).map (fun z => (J z.1,F (S z.1,X z.1 + z.2)))

theorem swap_info {ν : Measure (ι × B)} [IsProbabilityMeasure ν] :
    ListIndex.info (ν.map Prod.swap) u = klDiv ν (u.prod ν.snd) := by
  rw [ListIndex.info,Measure.fst_map_swap,← Measure.prod_swap (μ := u) (ν := ν.snd)]
  refine le_antisymm (klDiv_map_le _ _ measurable_swap) ?_
  have h := klDiv_map_le (ν.map Prod.swap) ((u.prod ν.snd).map Prod.swap) measurable_swap
  rw [Measure.map_map measurable_swap measurable_swap,
    Measure.map_map measurable_swap measurable_swap,
    show (Prod.swap ∘ Prod.swap : ι × B → ι × B) = id from rfl, Measure.map_id,Measure.map_id] at h
  exact h

theorem read_le (hJ : Measurable J) (hS : Measurable S) (hX : Measurable X)
    (hF : Measurable F) :
    let ν := reading μ J S X F
    let m₀ := μ.prod (stdGaussian (Space n))
    let obs := fun z : Ω × Space n => (S z.1,X z.1 + z.2)
    klDiv ν (u.prod ν.snd) ≤
      klDiv (m₀.map (fun z => (J z.1,obs z))) (u.prod (m₀.map obs)) := by
  intro ν m₀ obs
  have ho : Measurable obs := (hS.comp measurable_fst).prodMk
    ((hX.comp measurable_fst).add measurable_snd)
  have hj : Measurable (fun z : Ω × Space n => J z.1) := hJ.comp measurable_fst
  have h : Measurable (Prod.map (id : ι → ι) F) := measurable_id.prodMap hF
  have hr : ν.snd = (m₀.map obs).map F := by
    change (m₀.map (fun z => (J z.1,(F ∘ obs) z))).snd = _
    rw [Measure.snd,Measure.map_map measurable_snd (hj.prodMk (hF.comp ho)),
      Measure.map_map hF ho]
    rfl
  have hh := klDiv_map_le (m₀.map (fun z => (J z.1,obs z))) (u.prod (m₀.map obs)) h
  rw [Measure.map_map h (hj.prodMk ho),← Measure.map_prod_map _ _ measurable_id hF,
    Measure.map_id] at hh
  rw [hr]
  exact hh

theorem swap_entropy (hJ : Measurable J) (hS : Measurable S) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖ ^ 2) μ) :
    entropyGiven μ (fun z => (J z,S z)) X = entropyGiven μ (fun z => (S z,J z)) X :=
  by
    have h₁ := Channel.entropyGiven_refinement (hJ.prodMk hS) hX hi
      (measurable_swap (α := ι) (β := W))
    have h₂ := Channel.entropyGiven_refinement (hS.prodMk hJ) hX hi
      (measurable_swap (α := W) (β := ι))
    simp only [Function.comp_def,Prod.swap_prod_mk] at h₁ h₂
    exact le_antisymm h₁ h₂

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure u] in
theorem index_product (hJ : Measurable J) (hS : Measurable S)
    (he : μ.map (fun z => (J z,S z)) = u.prod (μ.map S)) :
    (μ.prod (stdGaussian (Space n))).map (fun z => (J z.1,S z.1)) =
      u.prod ((μ.prod (stdGaussian (Space n))).map (fun z => S z.1)) := by
  have h := measurePreserving_fst (μ := μ) (ν := stdGaussian (Space n))
  have hj := Measure.map_map (hJ.prodMk hS) h.measurable (μ := μ.prod (stdGaussian (Space n)))
  have hs := Measure.map_map hS h.measurable (μ := μ.prod (stdGaussian (Space n)))
  rw [h.map_eq,he] at hj
  rw [h.map_eq] at hs
  exact hj.symm.trans (congrArg u.prod hs)


/-- A deterministic postprocessing of the labelled output supplies
a lower bound on the entropy decrease on decoding the index. -/
theorem index_bound (hJ : Measurable J) (hS : Measurable S) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖ ^ 2) μ) (hF : Measurable F)
    (he : μ.map (fun z => (J z,S z)) = u.prod (μ.map S)) :
    let ν := reading μ J S X F
    (klDiv ν (u.prod ν.snd)).toReal ≤
      entropyGiven μ S X - entropyGiven μ (fun z => (S z,J z)) X := by
  intro ν
  let m₀ := μ.prod (stdGaussian (Space n))
  let Y := fun z : Ω × Space n => X z.1 + z.2
  have hy : Measurable Y := (hX.comp measurable_fst).add measurable_snd
  have ha := Channel.information_eq (hJ.prodMk hS) hX hi measurable_snd
  have ht := Channel.information_index m₀ (hS.comp measurable_fst)
    (hJ.comp measurable_fst) hy (index_product hJ hS he)
  have hc : Channel.information m₀ (fun z => (J z.1,S z.1)) Y measurable_snd ≠ ∞ ∧
      (Channel.information m₀ (fun z => (J z.1,S z.1)) Y measurable_snd).toReal =
        entropyGiven μ S X - entropyGiven μ (fun z => (J z,S z)) X := ha
  have hd : klDiv ν (u.prod ν.snd) ≤
      Channel.information m₀ (fun z => (J z.1,S z.1)) Y measurable_snd :=
    (read_le (μ := μ) (u := u) hJ hS hX hF).trans_eq ht.symm
  rw [← swap_entropy hJ hS hX hi,← hc.2]
  exact ENNReal.toReal_mono hc.1 hd

end Index

theorem label_product {Ω U W ι : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace ι] {μ : Measure Ω}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {u : Measure ι} [IsProbabilityMeasure u]
    {J : Ω → ι} {r : Ω → U} {f : U → W}
    (hm : MeasurePreserving (fun z => (J z,r z)) μ (u.prod ρ)) (hf : Measurable f) :
    μ.map (fun z => (J z,f (r z))) = u.prod (μ.map (fun z => f (r z))) := by
  have ha : MeasurePreserving r μ ρ := measurePreserving_snd.comp hm
  have hb : MeasurePreserving f ρ (ρ.map f) := ⟨hf,rfl⟩
  have h := ((MeasurePreserving.id u).prod hb).comp hm
  have hc : μ.map (fun z => f (r z)) = ρ.map f := (hb.comp ha).map_eq
  rw [hc]
  exact h.map_eq

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Nonempty ι] {n k : ℕ} {p v σ τ g q : ℝ}

abbrev Side (ι : Type) (n : ℕ) := (ι → Space n) × Space n × (ι → ℝ)

theorem product₁ (e : Space n) (x b p v : ℝ) :
    (source₁ ι n).map (fun z => (z.2.2,side₁ e x b p v z)) =
      (Fano.uniform ι).prod ((source₁ ι n).map (side₁ e x b p v)) := by
  have hm : MeasurePreserving (fun z : Source₁ ι n => (z.2.2,z.1,z.2.1))
      (source₁ ι n) ((Fano.uniform ι).prod ((lists ι n).prod (seeds ι (Space n)))) :=
    (exchange (lists ι n) (Fano.uniform ι) (seeds ι (Space n))).comp
      ((MeasurePreserving.id _).prod Measure.measurePreserving_swap)
  exact label_product (Ω := Source₁ ι n) (r := fun z => (z.1,z.2.1)) (J := fun z => z.2.2) hm
    (measurable_fst.prodMk (measurable_label e x b p v))

theorem product₂ (e : Space n) (x b p v : ℝ) :
    (source₂ ι n).map (fun z => (z.2.1,side₂ e x b p v z)) =
      (Fano.uniform ι).prod ((source₂ ι n).map (side₂ e x b p v)) := by
  have hm : MeasurePreserving (fun z : Source₂ ι n => (z.2.1,z.1,z.2.2))
      (source₂ ι n) ((Fano.uniform ι).prod ((lists ι n).prod (seeds ι (Space n)))) :=
    exchange (lists ι n) (Fano.uniform ι) (seeds ι (Space n))
  exact label_product (Ω := Source₂ ι n) (r := fun z => (z.1,z.2.2)) (J := fun z => z.2.1) hm
    (measurable_fst.prodMk (measurable_label e x b p v))

def post₁ (v : ℝ) (z : Side ι n × Space n) : Readout.Observation ι (Space n) :=
  (z.1.1,z.1.2.2,(1 / √v) • (z.2 - z.1.2.1))

def post₂ (z : Side ι n × Space n) : Observation ι (Space n) := (z.1.1,z.1.2,z.2)

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem measurable_post₁ (v : ℝ) : Measurable (post₁ (ι := ι) (n := n) v) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk
    ((measurable_snd.sub measurable_fst.snd.fst).const_smul (1 / √v)))

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem measurable_post₂ : Measurable (post₂ (ι := ι) (n := n)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)

theorem reading₁ (e : Space n) (x b p v σ g q : ℝ) :
    reading (source₁ ι n) (fun z => z.2.2) (side₁ e x b p v) (mix₁ p v σ g q) (post₁ v) =
      (drawLaw₁ ι n).map (clean v ∘ channel₁ e x b p v σ g q) := by
  have hm := measurePreserving_prodAssoc (lists ι n)
    ((seeds ι (Space n)).prod (Fano.uniform ι)) (stdGaussian (Space n))
  have hh : MeasurePreserving MeasurableEquiv.prodAssoc
      ((source₁ ι n).prod (stdGaussian (Space n))) (drawLaw₁ ι n) := hm
  rw [← hh.map_eq,Measure.map_map ((measurable_clean v).comp
    (measurable_channel₁ e x b p v σ g q)) hh.measurable]
  rfl

theorem reading₂ (e : Space n) (x b p v σ τ g q : ℝ) :
    reading (source₂ ι n) (fun z => z.2.1) (side₂ e x b p v) (mix₂ p v σ τ g q) post₂ =
      (drawLaw₂ ι n).map (Prod.swap ∘ channel₂ e x b p v σ τ g q) := by
  have hm := measurePreserving_prodAssoc (lists ι n)
    ((Fano.uniform ι).prod (seeds ι (Space n))) (stdGaussian (Space n))
  have hh : MeasurePreserving MeasurableEquiv.prodAssoc
      ((source₂ ι n).prod (stdGaussian (Space n))) (drawLaw₂ ι n) := hm
  rw [← hh.map_eq,Measure.map_map (measurable_swap.comp
    (measurable_channel₂ e x b p v σ τ g q)) hh.measurable]
  rfl

/-- The extra contribution to c₁ above a₁ is at least the information
used in the marked decoder proof. -/
theorem rate₁ (hn : 0 < n) (hg : 0 < g) (hs : 0 < s k n) (hv : 0 < w g k n)
    (hσ : σ^2 = 1) [Nonempty (Index k n)] :
    let S := side₁ (ι := Index k n) (axis n) (x k n) (Detection.threshold (Separation.β k)
      (x k n)) (P k n) (w g k n)
    let X := mix₁ (ι := Index k n) (n := n) (P k n) (w g k n) σ g (Q k n)
    IndexRate.rate g k n ≤ 2 / (n:ℝ) * (entropyGiven (source₁ (Index k n) n) S X -
      entropyGiven (source₁ (Index k n) n) (fun z => (S z,z.2.2)) X) := by
  intro S X
  have hq : 0 < Q k n := by unfold Q; positivity
  let b := Detection.threshold (Separation.β k) (x k n)
  have hJ : Measurable (fun z : Source₁ (Index k n) n => z.2.2) := measurable_snd.snd
  have hh := index_bound hJ
    (measurable_side₁ (axis n) (x k n) b (P k n) (w g k n))
    (measurable_mix₁ (P k n) (w g k n) σ g (Q k n))
    (energy_mix₁ hn hq hσ (P k n) (w g k n) g) (measurable_post₁ (w g k n))
    (product₁ _ _ _ _ _)
  dsimp only at hh
  rw [reading₁,channel_read hv hσ hg hq hs rfl] at hh
  have hi : IndexRate.amount g k n ≤ entropyGiven (source₁ (Index k n) n) S X -
      entropyGiven (source₁ (Index k n) n) (fun z => (S z,z.2.2)) X := hh
  rw [IndexRate.rate,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

/-- With the full common label at receiver two the corresponding
conditional entropy decrease covers the conservative b₂ row. -/
theorem rate₂ (hn : 0 < n) (hg : 0 < g) (hv : 0 < w g k n) (hp : w g k n < P k n)
    (hσ : σ^2 = 1) (hτ : τ^2 = 1) [Nonempty (Index k n)] :
    let S := side₂ (ι := Index k n) (axis n) (x k n) (Detection.threshold (Separation.β k)
      (x k n)) (P k n) (w g k n)
    let X := mix₂ (ι := Index k n) (n := n) (P k n) (w g k n) σ τ g (Q k n)
    (MarkedRows.row g k n).b₂ ≤ 2 / (n:ℝ) * (entropyGiven (source₂ (Index k n) n) S X -
      entropyGiven (source₂ (Index k n) n) (fun z => (S z,z.2.1)) X) := by
  intro S X
  have hq : 0 < Q k n := by unfold Q; positivity
  let b := Detection.threshold (Separation.β k) (x k n)
  have hJ : Measurable (fun z : Source₂ (Index k n) n => z.2.1) := measurable_snd.fst
  have hh := index_bound hJ
    (measurable_side₂ (axis n) (x k n) b (P k n) (w g k n))
    (measurable_mix₂ (P k n) (w g k n) σ τ g (Q k n))
    (energy_mix₂ hn hq hσ (P k n) (w g k n) τ g) measurable_post₂
    (product₂ _ _ _ _ _)
  dsimp only at hh
  have hm := measurable_channel₂ (ι := Index k n) (axis n) (x k n) b (P k n) (w g k n)
    σ τ g (Q k n)
  rw [reading₂,← Measure.map_map measurable_swap hm,channel₂_law] at hh
  have hc := channel_bound hn hg hv hp hσ hτ (axis n) (x k n) b
  rw [channel₂_law,mul_div_right_comm] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let ν := augmented (Index k n) (axis n) (x k n) b (P k n) (w g k n) σ τ g (Q k n)
  have ht := swap_info (ν := ν.map Prod.swap) (u := Fano.uniform (Index k n))
  rw [Measure.map_map measurable_swap measurable_swap,
    show (Prod.swap ∘ Prod.swap : Observation (Index k n) (Space n) × Index k n →
      Observation (Index k n) (Space n) × Index k n) = id from rfl,Measure.map_id] at ht
  exact (congrArg ENNReal.toReal ht).trans_le hh

end Letters.MarkedScheme
