import Letters.Channel

/-! Conditional entropy after decoding. The desired signal becomes a known
translation. Revealing any further data from that sender leaves the other
sender's conditional law unchanged. We work with the same product input law
as in Channel.rows and attach a fresh Gaussian for the noisy observation. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory Smoothed
open scoped ProbabilityTheory

variable {n : ℕ}

section Product

variable {Ω Θ U V : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace U] [MeasurableSpace V]

private theorem extra_factor (ρ : Measure U) (τ : Measure V)
    [IsFiniteMeasure ρ] [IsFiniteMeasure τ] (K : Kernel V (Space n)) [IsMarkovKernel K] :
    (ρ.prod (τ ⊗ₘ K)).map MeasurableEquiv.prodAssoc.symm =
      ρ.prod τ ⊗ₘ K.prodMkLeft U := by
  have he : Kernel.const U τ ⊗ₖ K.prodMkLeft U = Kernel.const U (τ ⊗ₘ K) := by
    ext a s hs
    rw [Kernel.compProd_apply hs, Kernel.const_apply, Kernel.const_apply,
      Measure.compProd_apply hs]
    rfl
  have h := Measure.compProd_assoc (μ := ρ) (κ := Kernel.const U τ) (η := K.prodMkLeft U)
  rw [he, Measure.compProd_const, Measure.compProd_const] at h
  exact h

variable (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Ω → U} {B : Θ → V} {Z : Θ → Space n}

/-- Conditional distribution of the interfering signal given both labels.
The first user's label may include its entire input. -/
theorem conditional_second (hA : Measurable A) (hB : Measurable B) (hZ : Measurable Z) :
    condDistrib (fun w => Z w.2) (Prod.map A B) (μ.prod ν) =ᵐ[(μ.prod ν).map (Prod.map A B)]
      (condDistrib Z B ν).prodMkLeft U := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (hA.prodMap hB) (hZ.comp measurable_snd) ?_
  rw [← Measure.map_prod_map _ _ hA hB]
  calc
    _ = ((μ.map A).prod (ν.map (fun t => (B t, Z t)))).map
        MeasurableEquiv.prodAssoc.symm := by
      rw [Measure.map_prod_map _ _ hA (hB.prodMk hZ),
        Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hA.prodMap (hB.prodMk hZ))]
      rfl
    _ = _ := by
      rw [← compProd_map_condDistrib hB.aemeasurable hZ.aemeasurable, extra_factor]

/-- Dropping independent side information before taking a noisy entropy. -/
theorem entropyGiven_second (hA : Measurable A) (hB : Measurable B) (hZ : Measurable Z) :
    entropyGiven (μ.prod ν) (Prod.map A B) (fun w => Z w.2) = entropyGiven ν B Z := by
  have : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  unfold entropyGiven conditional
  calc
    _ = ∫ w, entropy (condDistrib Z B ν w.2) id ∂(μ.prod ν).map (Prod.map A B) := by
      apply integral_congr_ae
      filter_upwards [conditional_second μ ν hA hB hZ] with w hw
      rw [hw, Kernel.prodMkLeft_apply]
    _ = _ := by
      rw [← Measure.map_prod_map _ _ hA hB, integral_fun_snd (fun b =>
        entropy (condDistrib Z B ν b) id), probReal_univ, one_smul]

/-- The subtracted entropy can be computed on the second user's space only. -/
theorem residual_eq (a : ℝ) (x y : Input n) :
    residual a x y = entropyGiven y.μ y.label (fun t => a • y.X t) := by
  have hm : (x.μ.prod y.μ).map (fun w => y.label w.2) = y.μ.map y.label := by
    rw [← Function.comp_def, ← Measure.map_map y.measurable_label measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  unfold residual entropyGiven conditional
  rw [hm]
  apply integral_congr_ae
  filter_upwards [condDistrib_snd_prod (μ := y.μ) y.measurable_label.aemeasurable
    (y.measurable_X.const_smul a).aemeasurable x.μ] with w hw
  exact congrArg (fun m => entropy m id) hw

end Product

/-- Revealing enough of the desired user's data to reconstruct its signal
leaves exactly the same residual for every choice of such data. -/
theorem after_decoding (a : ℝ) (x y : Input n) {U : Type} [MeasurableSpace U]
    {A : x.Ω → U} (hA : Measurable A) {f : U → Space n}
    (hf : Measurable f) (hX : x.X = f ∘ A) :
    entropyGiven (x.μ.prod y.μ) (Prod.map A y.label)
      (fun w => x.X w.1 + a • y.X w.2) = residual a x y := by
  have he := entropyGiven_translate (μ := x.μ.prod y.μ)
    (hA.prodMap y.measurable_label) ((y.measurable_X.const_smul a).comp measurable_snd)
    (hf.comp measurable_fst)
  rw [residual_eq]
  refine Eq.trans ?_ (he.trans (entropyGiven_second x.μ y.μ hA y.measurable_label
    (y.measurable_X.const_smul a)))
  congr 1
  funext w
  rw [hX, add_comm]
  rfl

section Observation

variable {U : Type} [MeasurableSpace U]

/-- The actual observation, on an independent Gaussian extension of the two
input spaces. All decoding tests at this receiver use the same observation. -/
def observation (a : ℝ) (x y : Input n) (w : (x.Ω × y.Ω) × Space n) : Space n :=
  x.X w.1.1 + a • y.X w.1.2 + w.2

def observed (a : ℝ) (x y : Input n) (L : x.Ω × y.Ω → U) : ℝ :=
  differentialEntropyGiven ((x.μ.prod y.μ).prod (stdGaussian (Space n)))
    (L ∘ Prod.fst) (observation a x y)

theorem observed_eq (a : ℝ) (x y : Input n) {L : x.Ω × y.Ω → U} (hL : Measurable L) :
    observed a x y L = entropyGiven (x.μ.prod y.μ) L
      (fun w => x.X w.1 + a • y.X w.2) := by
  let μ := x.μ.prod y.μ
  let γ := stdGaussian (Space n)
  let Y := fun w : x.Ω × y.Ω => x.X w.1 + a • y.X w.2
  have hY : Measurable Y := (x.measurable_X.comp measurable_fst).add
    ((y.measurable_X.comp measurable_snd).const_smul a)
  have he : (μ.prod γ).map Prod.snd = γ := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hi : IndepFun (fun w : (x.Ω × y.Ω) × Space n => (L w.1, Y w.1)) Prod.snd
      (μ.prod γ) := indepFun_prod (hL.prodMk hY) measurable_id
  have hm : (μ.prod γ).map (L ∘ Prod.fst) = μ.map L := by
    rw [← Measure.map_map hL measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  refine Eq.trans (differentialEntropyGiven_add (hL.comp measurable_fst)
    (hY.comp measurable_fst) measurable_snd he hi) ?_
  unfold entropyGiven conditional
  rw [hm]
  apply integral_congr_ae
  filter_upwards [condDistrib_fst_prod (μ := μ) hL.aemeasurable hY.aemeasurable γ] with w hw
  exact congrArg (fun m => entropy m id) hw

/-- Labels known before decoding. -/
def before (a : ℝ) (x y : Input n) (u v : Bool) : ℝ :=
  match u, v with
  | true, true => observed a x y (fun w => (x.label w.1, y.label w.2))
  | false, true => observed a x y (fun w => y.label w.2)
  | true, false => observed a x y (fun w => x.label w.1)
  | false, false => observed a x y (fun _ => ())

/-- After decoding, the receiver knows the desired input and the other
label. It retains its own label when it was given before decoding. -/
def decoded (a : ℝ) (x y : Input n) (u : Bool) : ℝ :=
  if u then observed a x y (Prod.map (fun t => (x.X t, x.label t)) y.label)
  else observed a x y (Prod.map x.X y.label)

theorem before_eq (a : ℝ) (x y : Input n) (u v : Bool) :
    before a x y u v = output a x y u v := by
  have hx := x.measurable_label
  have hy := y.measurable_label
  cases u <;> cases v <;> exact observed_eq a x y (by fun_prop)

theorem decoded_eq (a : ℝ) (x y : Input n) (u : Bool) :
    decoded a x y u = residual a x y := by
  cases u
  · exact (observed_eq a x y (x.measurable_X.prodMap y.measurable_label)).trans
      (after_decoding a x y x.measurable_X measurable_id rfl)
  · have hm := x.measurable_X.prodMk x.measurable_label
    exact (observed_eq a x y (hm.prodMap y.measurable_label)).trans
      (after_decoding a x y hm measurable_fst rfl)

/-- Every row is the difference of two conditional differential entropies
of one and the same noisy output, in doubled units per channel use. -/
theorem row_observed (a : ℝ) (x y : Input n) (u v : Bool) :
    row a x y u v = 2 / (n : ℝ) * (before a x y u v - decoded a x y u) := by
  rw [before_eq, decoded_eq]
  rfl

end Observation

end Letters.Channel
