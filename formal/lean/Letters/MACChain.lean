import Letters.ChannelValid
import Mathlib.Topology.UnitInterval

/-! The three inputs decoded at one receiver are a private seed, its
own common word and the other common word. Independence before observing
the noisy sum gives the four submodularity inequalities for the order
own common, other common, private. -/
noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory InformationTheory Smoothed
open scoped ENNReal

variable {n : ℕ}

section Ranks

variable (a : ℝ) (x y : Input n)

/-- Rank of a subset whose complement is described by the label L.
For a deterministic seeded encoder the full conditioning entropy is the
residual, as proved in `mac_bottom`. -/
def subsetRank {A : Type} [MeasurableSpace A] (L : x.Ω × y.Ω → A) : ℝ :=
  2 / (n:ℝ) * (entropyGiven (x.μ.prod y.μ) L
    (fun z => x.X z.1 + a • y.X z.2) - residual a x y)

/-- The seven ranks, in doubled nats per coordinate. The four subsets
containing the seed are the original four rows by definition. -/
def mac (U : x.Ω → unitInterval) : MAC :=
  ⟨row a x y true true,
   subsetRank a x y (fun z => (U z.1, y.label z.2)),
   subsetRank a x y (fun z => (U z.1, x.label z.1)),
   row a x y false true, row a x y true false,
   subsetRank a x y (fun z => U z.1), row a x y false false⟩

private theorem subsetRank_le {A : Type} [MeasurableSpace A] {L : x.Ω × y.Ω → A}
    (hL : Measurable L) : subsetRank a x y L ≤ row a x y false false := by
  have hm := (x.measurable_X.comp measurable_fst).add
    ((y.measurable_X.comp measurable_snd).const_smul a)
  have he := entropyGiven_refinement hL hm (signal_energy a x y) (measurable_const (a := ()))
  exact mul_le_mul_of_nonneg_left (sub_le_sub he le_rfl) (by positivity)

theorem mac_upper {U : x.Ω → unitInterval} (hU : Measurable U) :
    (mac a x y U).w ≤ (mac a x y U).uwv ∧ (mac a x y U).v ≤ (mac a x y U).uwv ∧
    (mac a x y U).wv ≤ (mac a x y U).uwv :=
  ⟨subsetRank_le a x y ((hU.comp measurable_fst).prodMk (y.measurable_label.comp measurable_snd)),
    subsetRank_le a x y ((hU.comp measurable_fst).prodMk (x.measurable_label.comp measurable_fst)),
    subsetRank_le a x y (hU.comp measurable_fst)⟩

theorem mac_bottom {U : x.Ω → unitInterval} (hU : Measurable U)
    {f : x.W × unitInterval → Space n} (hf : Measurable f)
    (he : ∀ z, x.X z = f (x.label z, U z)) :
    entropyGiven (x.μ.prod y.μ) (fun z => ((x.label z.1,U z.1),y.label z.2))
      (fun z => x.X z.1 + a • y.X z.2) = residual a x y :=
  after_decoding a x y (A := fun z => (x.label z,U z)) (f := f)
    (x.measurable_label.prodMk hU) hf (funext he)

end Ranks

section Independence

variable {Ω Γ A B C : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem append_independent {J : Ω → A} {S : Ω → B} {T : Γ → C}
    (hJ : Measurable J) (hS : Measurable S) (hT : Measurable T) (hi : IndepFun J S μ) :
    IndepFun (fun z => J z.1) (fun z => (S z.1,T z.2)) (μ.prod ν) := by
  have hu : IsProbabilityMeasure (μ.map J) :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr inferInstance
  have hs : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have ht : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hj : MeasurePreserving J μ (μ.map J) := ⟨hJ,rfl⟩
  have hl : MeasurePreserving S μ (μ.map S) := ⟨hS,rfl⟩
  have hk : MeasurePreserving T ν (ν.map T) := ⟨hT,rfl⟩
  have hh : MeasurePreserving (fun z => (J z,S z)) μ ((μ.map J).prod (μ.map S)) :=
    ⟨hJ.prodMk hS,hi.map_prod_eq_prod_map_map hJ.aemeasurable hS.aemeasurable⟩
  exact (indepFun_iff_hasLaw_prodMk_prod (hj.comp measurePreserving_fst).hasLaw
    (hl.prod hk).hasLaw).mpr
      ((measurePreserving_prodAssoc _ _ _).comp (hh.prod hk)).hasLaw

variable {J : Ω → A} {S : Ω → B} {X : Ω → Space n}

private theorem label_gain (hJ : Measurable J) (hS : Measurable S)
    (hX : Measurable X) (hi : Integrable (fun z => ‖X z‖ ^ 2) μ) (hind : IndepFun J S μ) :
    let ρ := μ.prod (stdGaussian (Space n))
    let obs := fun z : Ω × Space n => (S z.1, X z.1 + z.2)
    let D := klDiv (ρ.map (fun z => (J z.1, obs z))) ((μ.map J).prod (ρ.map obs))
    D ≠ ∞ ∧ D.toReal = entropyGiven μ S X - entropyGiven μ (fun z => (J z,S z)) X := by
  let ρ := μ.prod (stdGaussian (Space n))
  let Y := fun z : Ω × Space n => X z.1 + z.2
  have hy : Measurable Y := (hX.comp measurable_fst).add measurable_snd
  have : IsProbabilityMeasure (μ.map J) :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr inferInstance
  have he : ρ.map (fun z => (J z.1,S z.1)) = (μ.map J).prod (ρ.map (S ∘ Prod.fst)) := by
    change ρ.map ((fun z => (J z,S z)) ∘ Prod.fst) = _
    rw [← Measure.map_map (hJ.prodMk hS) measurable_fst, ← Measure.map_map hS measurable_fst,
      measurePreserving_fst.map_eq]
    exact hind.map_prod_eq_prod_map_map hJ.aemeasurable hS.aemeasurable
  have h := information_eq (hJ.prodMk hS) hX hi measurable_snd
  rw [show information ρ ((fun z => (J z,S z)) ∘ Prod.fst) Y measurable_snd = _
    from information_index ρ (hS.comp measurable_fst) (hJ.comp measurable_fst) hy he] at h
  exact h

/-- Adding an independent message to the side information cannot reduce
the gain from decoding J. Both sides include S among the known messages. -/
theorem independent_refinement {f : B → C} (hJ : Measurable J) (hS : Measurable S)
    (hX : Measurable X) (hi : Integrable (fun z => ‖X z‖ ^ 2) μ)
    (hind : IndepFun J S μ) (hf : Measurable f) :
    entropyGiven μ (f ∘ S) X - entropyGiven μ (fun z => (J z, f (S z))) X ≤
      entropyGiven μ S X - entropyGiven μ (fun z => (J z,S z)) X := by
  have h₁ := label_gain hJ (hf.comp hS) hX hi (hind.comp measurable_id hf)
  have h₂ := label_gain hJ hS hX hi hind
  let ρ := μ.prod (stdGaussian (Space n))
  let obs := fun z : Ω × Space n => (S z.1, X z.1 + z.2)
  let F : B × Space n → C × Space n := Prod.map f id
  have hF : Measurable F := hf.prodMap measurable_id
  have ho : Measurable obs := (hS.comp measurable_fst).prodMk
    ((hX.comp measurable_fst).add measurable_snd)
  have hj : Measurable (fun z : Ω × Space n => J z.1) := hJ.comp measurable_fst
  have hd := klDiv_map_le (ρ.map (fun z => (J z.1,obs z))) ((μ.map J).prod (ρ.map obs))
    (measurable_id.prodMap hF)
  rw [Measure.map_map (measurable_id.prodMap hF) (hj.prodMk ho),
    ← Measure.map_prod_map _ _ measurable_id hF, Measure.map_id, Measure.map_map hF ho] at hd
  exact h₁.2.symm.trans_le ((ENNReal.toReal_mono h₂.1 hd).trans_eq h₂.2)

end Independence

private theorem scaled_chain {k r h hU hW hV hUW hUV hWV : ℝ} (hk : 0 ≤ k)
    (hw : h - hW ≤ hUV - r) (hv : hW - hUW ≤ hWV - r)
    (huv : h - hW ≤ hV - hWV) (hu : h - hU ≤ hWV - r) :
    MAC.ChainBounds ⟨k*(hWV-r), k*(hUV-r), k*(hUW-r), k*(hV-r),
      k*(hW-r), k*(hU-r), k*(h-r)⟩ := by
  constructor
  · dsimp only
    linarith only [mul_le_mul_of_nonneg_left hw hk]
  · dsimp only
    linarith only [mul_le_mul_of_nonneg_left hv hk]
  · dsimp only
    linarith only [mul_le_mul_of_nonneg_left huv hk]
  · dsimp only
    linarith only [mul_le_mul_of_nonneg_left hu hk]

/-- At each receiver the private seed and both common labels give a
three-input multiple-access channel. No uniformity or finite-alphabet
assumption on the seed is used by the chain argument. -/
theorem mac_chain (a : ℝ) (x y : Input n) {U : x.Ω → unitInterval}
    (hU : Measurable U) (hi : IndepFun U x.label x.μ)
    {f : x.W × unitInterval → Space n} (hf : Measurable f)
    (he : ∀ z, x.X z = f (x.label z,U z)) :
    (mac a x y U).ChainBounds := by
  let μ := x.μ.prod y.μ
  let u := fun z : x.Ω × y.Ω => U z.1
  let w := fun z : x.Ω × y.Ω => x.label z.1
  let v := fun z : x.Ω × y.Ω => y.label z.2
  let X := fun z : x.Ω × y.Ω => x.X z.1 + a • y.X z.2
  have hu : Measurable u := hU.comp measurable_fst
  have hw : Measurable w := x.measurable_label.comp measurable_fst
  have hv : Measurable v := y.measurable_label.comp measurable_snd
  have hm : Measurable X := (x.measurable_X.comp measurable_fst).add
    ((y.measurable_X.comp measurable_snd).const_smul a)
  have hx : Integrable (fun z => ‖X z‖ ^ 2) μ := signal_energy a x y
  have hiu : IndepFun u (fun z => (w z,v z)) μ :=
    append_independent hU x.measurable_label y.measurable_label hi
  have hiw : IndepFun w (fun z => (u z,v z)) μ :=
    append_independent x.measurable_label hU y.measurable_label hi.symm
  have hiv : IndepFun w v μ := indepFun_prod x.measurable_label y.measurable_label
  have hb : entropyGiven μ (fun z => ((w z,u z),v z)) X = residual a x y :=
    mac_bottom a x y hU hf he
  have hrw : residual a x y ≤ entropyGiven μ (fun z => (w z,u z,v z)) X := by
    rw [← hb]
    have h := entropyGiven_refinement ((hw.prodMk hu).prodMk hv) hm hx
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact h
  have hru : residual a x y ≤ entropyGiven μ (fun z => (u z,w z,v z)) X := by
    rw [← hb]
    have h := entropyGiven_refinement ((hw.prodMk hu).prodMk hv) hm hx
      (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
    exact h
  have ht := trivial_label hm hx
  have h₁ := (independent_labels hm hx hw (hu.prodMk hv) hiw).trans
    (sub_le_sub le_rfl hrw)
  have h₂ : entropyGiven μ w X - entropyGiven μ (fun z => (u z,w z)) X ≤
      entropyGiven μ (fun z => (w z,v z)) X - residual a x y :=
    (independent_refinement hu (hw.prodMk hv) hm hx hiu measurable_fst).trans
      (sub_le_sub le_rfl hru)
  have h₃ := independent_labels hm hx hw hv hiv
  have h₄ := (independent_labels hm hx hu (hw.prodMk hv) hiu).trans
    (sub_le_sub le_rfl hru)
  rw [← ht] at h₁ h₃ h₄
  have h := scaled_chain (show 0 ≤ 2/(n:ℝ) by positivity) h₁ h₂ h₃ h₄
  exact h

end Letters.Channel
