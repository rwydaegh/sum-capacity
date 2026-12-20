import Six.OutputSecondDisclose

/-! The two information charges for disclosing the interfering data
cancel against one conditional entropy. Splitting the original
observation into U and its complement avoids conditioning a
divergence on one of its own coordinates. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift Real
open scoped ENNReal

variable {Ω U V W : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C : Ω → U} {N : Ω → V} {J : Ω → W} {m n : ℕ}

theorem sideH_eq {X : Ω → Space n} (q : ℝ) (hc : Measurable C) (hx : Measurable X) :
    sideH μ C X q = conditionalH μ X C q := by
  rw [sideH,conditionalH,flip_given μ (normal n q) hc hx]
  rfl

theorem swap_last {X : Ω → Space n} (q : ℝ) (hc : Measurable C) (hn : Measurable N)
    (hj : Measurable J) (hx : Measurable X) :
    givenD μ (fun z => ((C z,N z),J z)) X (normal n q) =
      givenD μ (fun z => ((C z,J z),N z)) X (normal n q) := by
  let e : (U × V) × W ≃ᵐ (U × W) × V :=
    ⟨⟨fun z => ((z.1.1,z.2),z.1.2), fun z => ((z.1.1,z.2),z.1.2),
      fun _ => rfl,fun _ => rfl⟩,(measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd,
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd⟩
  let f := fun z => ((C z,N z),J z)
  have hf : Measurable f := (hc.prodMk hn).prodMk hj
  let : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (f z,X z))) :=
    (Measure.isProbabilityMeasure_map_iff (hf.prodMk hx).aemeasurable).mpr inferInstance
  have he := kl_rearrange (μ.map (fun z => (f z,X z))) ((μ.map f).prod (normal n q))
    (e.prodCongr (MeasurableEquiv.refl (Space n)))
  have hm := Measure.map_prod_map (μ.map f) (normal n q) e.measurable measurable_id
  rw [Measure.map_id,Measure.map_map e.measurable hf] at hm
  rw [Measure.map_map (e.prodCongr (MeasurableEquiv.refl (Space n))).measurable (hf.prodMk hx)] at he
  erw [← hm] at he
  exact he

variable [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace V] [Nonempty V]
    {X : Ω → Space m} {Y : Ω → Space n}

local notation "CN" => (fun z => (C z,N z))
local notation "CX" => (fun z => (C z,X z))
local notation "XY" => (fun z => (X z,Y z))

/-- The order of the two disclosures is immaterial. The second charge
only concerns the complement of the already observed X. -/
theorem combine_charges {p q : ℝ}
    (hc : Measurable C) (hn : Measurable N) (hx : Measurable X) (hy : Measurable Y)
    (hj : klDiv (μ.map XY) ((normal m p).prod (normal n q)) ≠ ∞)
    (hi : mi μ CN XY ≠ ∞) :
    mi μ C XY ≠ ∞ ∧ conditionalInfo μ CX Y N ≠ ∞ ∧
    2 * (mi μ C XY).toReal + sideH μ C X p + 2 * (conditionalInfo μ CX Y N).toReal =
      sideH μ CN X p + 2 * (mi μ CN XY).toReal := by
  let : IsProbabilityMeasure (μ.map XY) :=
    (Measure.isProbabilityMeasure_map_iff (hx.prodMk hy).aemeasurable).mpr inferInstance
  have he : mi μ CN XY = mi μ C XY + conditionalInfo μ C XY N :=
    information_chain μ (μ.map XY) hc (hx.prodMk hy) hn
  have hf := (ENNReal.add_ne_top.mp (he.symm.trans_ne hi)).1
  obtain ⟨_,h₀,he₀⟩ := pair_chain μ hc hx hy hj hf
  obtain ⟨_,h₁,he₁⟩ := pair_chain μ (hc.prodMk hn) hx hy hj hi
  have hc' : conditionalKL μ Y (fun z => (CN z,X z)) q =
      conditionalKL μ Y CX q + conditionalInfo μ CX Y N := by
    have hh : givenD μ (fun z => (CN z,X z)) Y (normal n q) =
        givenD μ CX Y (normal n q) + conditionalInfo μ CX Y N :=
      (swap_last μ q hc hn hx hy).trans (information_chain μ _ (hc.prodMk hx) hy hn)
    rw [flip_given μ _ ((hc.prodMk hn).prodMk hx) hy,
      flip_given μ _ (hc.prodMk hx) hy] at hh
    exact hh
  have h₂ := (ENNReal.add_ne_top.mp (hc'.symm.trans_ne h₁)).2
  rw [conditionalH] at he₀ he₁
  rw [hc', ENNReal.toReal_add h₀ h₂] at he₁
  exact ⟨hf,h₂,by linarith only [he₀,he₁]⟩

end Six.OutputSecond
