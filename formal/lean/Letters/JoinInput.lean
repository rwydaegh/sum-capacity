import Letters.FiniteChannel
import Letters.ChannelInfo
import Letters.EntropyProduct

/-! Independent concatenation of two Gaussian channel letters.
The two users draw independently, and within each user the two blocks
are independent. The pairs are regrouped by block to add their entropies. -/
noncomputable section

namespace Letters.Channel
open MeasureTheory ProbabilityTheory Smoothed

variable {n m : ℕ}

namespace Concatenation

section Transfers

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]

def regroup (z : (A × B) × C × D) : (A × C) × B × D :=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

theorem measurable_regroup : Measurable (regroup (A := A) (B := B) (C := C) (D := D)) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

theorem regroup_law (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] :
    MeasurePreserving regroup ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h : MeasurePreserving (fun z : B × C × D => (z.2.1,z.1,z.2.2))
      (β.prod (γ.prod δ)) (γ.prod (β.prod δ)) :=
    (measurePreserving_prodAssoc γ β δ).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id δ)).comp
        ((measurePreserving_prodAssoc β γ δ).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc α γ (β.prod δ)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id α).prod h).comp (measurePreserving_prodAssoc α β (γ.prod δ)))

variable {μ : Measure A} [IsProbabilityMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]

/-- Pulling the label and signal back together preserves their conditional
entropy, since both marginal and joint laws are unchanged. -/
theorem transfer {T : A → B} {L : B → C} {X : B → Space n}
    (ht : MeasurePreserving T μ ν) (hl : Measurable L) (hx : Measurable X) :
    entropyGiven μ (L ∘ T) (X ∘ T) = entropyGiven ν L X := by
  have h₁ : μ.map (L ∘ T) = ν.map L := by
    rw [← Measure.map_map hl ht.measurable,ht.map_eq]
  have h₂ : condDistrib (X ∘ T) (L ∘ T) μ = condDistrib X L ν := by
    have h : μ.map (fun z => ((L ∘ T) z,(X ∘ T) z)) = ν.map (fun z => (L z,X z)) := by
      exact (Measure.map_map (hl.prodMk hx) ht.measurable).symm.trans (by rw [ht.map_eq])
    unfold condDistrib
    congr 1
  rw [entropyGiven,entropyGiven,h₁,h₂]

/-- An invertible recoding of the labels leaves the two prediction
problems equivalent. Only a left inverse is needed. -/
theorem relabel {L : A → C} {X : A → Space n} {f : C → D} {g : D → C}
    (hl : Measurable L) (hx : Measurable X) (hi : Integrable (fun z => ‖X z‖ ^ 2) μ)
    (hf : Measurable f) (hg : Measurable g) (he : Function.LeftInverse g f) :
    entropyGiven μ (f ∘ L) X = entropyGiven μ L X := by
  apply le_antisymm _ (entropyGiven_refinement hl hx hi hf)
  have h := entropyGiven_refinement (hf.comp hl) hx hi hg
  rw [show g ∘ f ∘ L = L from funext fun z => he (L z)] at h
  exact h

theorem join_energy {X : A → Space n} {Y : B → Space m}
    (hi : Integrable (fun z => ‖X z‖ ^ 2) μ) (hj : Integrable (fun z => ‖Y z‖ ^ 2) ν) :
    Integrable (fun z => ‖join (X z.1) (Y z.2)‖ ^ 2) (μ.prod ν) := by
  simp_rw [norm_join_sq]
  exact (hi.comp_fst ν).add (hj.comp_snd μ)

end Transfers

end Concatenation

open Concatenation

/-- Two independent draws by the same sender, retaining both labels. -/
def Input.join (x : Input n) (y : Input m) : Input (n+m) where
  Ω := x.Ω × y.Ω
  μ := x.μ.prod y.μ
  W := x.W × y.W
  label := Prod.map x.label y.label
  X := fun z => Channel.join (x.X z.1) (y.X z.2)
  measurable_label := x.measurable_label.prodMap y.measurable_label
  measurable_X := measurable_join (x.measurable_X.comp measurable_fst)
    (y.measurable_X.comp measurable_snd)
  energy := join_energy x.energy y.energy

theorem Input.FiniteAlphabet.join {x : Input n} {y : Input m}
    (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet) : (x.join y).FiniteAlphabet := by
  constructor
  · refine ((hx.1.prod hy.1).image (fun z => Channel.join z.1 z.2)).subset ?_
    rintro _ ⟨z,rfl⟩
    exact ⟨(x.X z.1,y.X z.2),⟨⟨z.1,rfl⟩,⟨z.2,rfl⟩⟩,rfl⟩
  · refine (hx.2.prod hy.2).subset ?_
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z.1,rfl⟩,⟨z.2,rfl⟩⟩

theorem Input.power_join (x : Input n) (y : Input m) (hn : 0 < n) (hm : 0 < m) :
    (↑(n+m) : ℝ) * (x.join y).power = n * x.power + m * y.power := by
  change (↑(n+m) : ℝ) * ((∫ z, ‖Channel.join (x.X z.1) (y.X z.2)‖^2 ∂x.μ.prod y.μ) /
    (↑(n+m) : ℝ)) = _
  simp_rw [norm_join_sq]
  rw [integral_add (x.energy.comp_fst y.μ) (y.energy.comp_snd x.μ),
    integral_fun_fst (fun u => ‖x.X u‖ ^ 2),integral_fun_snd (fun v => ‖y.X v‖ ^ 2),
    probReal_univ,probReal_univ,one_smul,one_smul,Input.power,Input.power,
    mul_div_cancel₀ _ (by positivity : (↑(n+m) : ℝ) ≠ 0),
    mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0),
    mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]

namespace Concatenation

def signal (a : ℝ) (x y : Input n) (w : x.Ω × y.Ω) := x.X w.1 + a • y.X w.2

theorem signal_measurable (a : ℝ) (x y : Input n) : Measurable (signal a x y) :=
  (x.measurable_X.comp measurable_fst).add ((y.measurable_X.comp measurable_snd).const_smul a)

theorem signal_join (a : ℝ) (x y : Input n) (x' y' : Input m) :
    signal a (x.join x') (y.join y') =
      (fun z : (x.Ω × y.Ω) × x'.Ω × y'.Ω =>
        join (signal a x y z.1) (signal a x' y' z.2)) ∘ regroup := by
  funext z
  simp only [signal,Input.join,join_add,join_smul]
  rfl

theorem regroup_output (a : ℝ) (x y : Input n) (x' y' : Input m)
    {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {A : x.Ω × y.Ω → U} {B : x'.Ω × y'.Ω → V} {f : U × V → W} {g : W → U × V}
    (hA : Measurable A) (hB : Measurable B) (hf : Measurable f) (hg : Measurable g)
    (he : Function.LeftInverse g f) :
    entropyGiven ((x.join x').μ.prod (y.join y').μ) ((f ∘ Prod.map A B) ∘ regroup)
      (signal a (x.join x') (y.join y')) =
    entropyGiven ((x.μ.prod y.μ).prod (x'.μ.prod y'.μ)) (Prod.map A B)
      (fun z => join (signal a x y z.1) (signal a x' y' z.2)) := by
  let Z := fun z : (x.Ω × y.Ω) × x'.Ω × y'.Ω =>
    join (signal a x y z.1) (signal a x' y' z.2)
  have hz : Measurable Z := measurable_join ((signal_measurable a x y).comp measurable_fst)
    ((signal_measurable a x' y').comp measurable_snd)
  have hi : Integrable (fun z => ‖Z z‖ ^ 2) ((x.μ.prod y.μ).prod (x'.μ.prod y'.μ)) :=
    join_energy (signal_energy a x y) (signal_energy a x' y')
  rw [signal_join]
  exact (transfer (regroup_law x.μ x'.μ y.μ y'.μ) (hf.comp (hA.prodMap hB)) hz).trans
    (relabel (hA.prodMap hB) hz hi hf hg he)

end Concatenation

private theorem output_join_map (a : ℝ) (x y : Input n) (x' y' : Input m)
    {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {A : x.Ω × y.Ω → U} {B : x'.Ω × y'.Ω → V} {f : U × V → W} {g : W → U × V}
    (hA : Measurable A) (hB : Measurable B) (hf : Measurable f) (hg : Measurable g)
    (he : Function.LeftInverse g f) :
    entropyGiven ((x.join x').μ.prod (y.join y').μ) ((f ∘ Prod.map A B) ∘ regroup)
      (signal a (x.join x') (y.join y')) =
    entropyGiven (x.μ.prod y.μ) A (signal a x y) +
      entropyGiven (x'.μ.prod y'.μ) B (signal a x' y') :=
  (regroup_output a x y x' y' hA hB hf hg he).trans
    (entropyGiven_prod _ _ hA hB (signal_measurable a x y) (signal_measurable a x' y')
      (signal_energy a x y) (signal_energy a x' y'))

/-- With both labels revealed, the label of the product is grouped by
sender. For the entropy sum it is grouped by block. -/
theorem output_join (a : ℝ) (x y : Input n) (x' y' : Input m) (i j : Bool) :
    output a (x.join x') (y.join y') i j =
      output a x y i j + output a x' y' i j := by
  cases i <;> cases j <;> simp only [output]
  · have h := output_join_map a x y x' y' (measurable_const (a := ())) (measurable_const (a := ()))
      (measurable_const (a := ())) (measurable_const (a := ((),()))) (fun _ => rfl)
    exact h
  · have h := output_join_map a x y x' y' (y.measurable_label.comp measurable_snd)
      (y'.measurable_label.comp measurable_snd) measurable_id measurable_id (fun _ => rfl)
    exact h
  · have h := output_join_map a x y x' y' (x.measurable_label.comp measurable_fst)
      (x'.measurable_label.comp measurable_fst) measurable_id measurable_id (fun _ => rfl)
    exact h
  · have h := output_join_map a x y x' y' (x.measurable_label.prodMap y.measurable_label)
      (x'.measurable_label.prodMap y'.measurable_label) measurable_regroup measurable_regroup
      (fun _ => rfl)
    exact h

theorem residual_join (a : ℝ) (x y : Input n) (x' y' : Input m) :
    residual a (x.join x') (y.join y') = residual a x y + residual a x' y' := by
  have hi {k : ℕ} (u : Input k) : Integrable (fun z => ‖a • u.X z‖ ^ 2) u.μ := by
    simp_rw [norm_smul,mul_pow]
    exact u.energy.const_mul _
  have h := entropyGiven_prod y.μ y'.μ y.measurable_label y'.measurable_label
    (y.measurable_X.const_smul a) (y'.measurable_X.const_smul a) (hi y) (hi y')
  simp only [Pi.smul_apply,join_smul] at h
  rw [residual_eq,residual_eq,residual_eq]
  exact h

theorem row_join (a : ℝ) (x y : Input n) (x' y' : Input m) (i j : Bool)
    (hn : 0 < n) (hm : 0 < m) :
    (↑(n+m) : ℝ) * row a (x.join x') (y.join y') i j =
      n * row a x y i j + m * row a x' y' i j := by
  rw [row,row,row,output_join,residual_join]
  have hnm : (↑(n+m) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Letters.Channel
