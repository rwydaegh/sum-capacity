import Six.OutputErrorActual
import Six.OutputErrorMeasured
import Six.OutputErrorTurnScore
import Six.OutputErrorCommon

/-! # The amplitude path on a product of the two sender experiments

The direct posterior letter is independent of the interferer's
entire experiment. Its tag and the shared reading are retained, but
only the residual in the active coordinates is moved along the path.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Real Set
  Comparison Frames PhasePrice FineRotation OutputSecond Six.OutputError.Gaussian
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω Ξ B β A₀ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace β] [MeasurableSpace A₀]
    {n m l : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d₀ : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
    (e : OrthonormalBasis (active d₀ w r) ℝ (Space m))
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (E₀ : Space l ≃ₗᵢ[ℝ] Space m)
    (X : Ω → Space l) (T : Ω → β) (O : β → Space m) (R : Ξ → Space m)
    (L : β × Ξ → B) (N : B → Space m) (A : β → Space m)
    {τ δ K₀ p₀ : ℝ} {v : Reference} {i j : Row} {f : Frame}

local notation "E" => Space m
local notation "γ" => stdGaussian E
local notation "κ" => ρ.prod ν
local notation "μ" => Measure.prod ν (Measure.prod (ρ.prod γ) γ)
local notation "M₀" => Measure.prod (Measure.prod κ γ) γ
local notation "Φ" => Ξ × (Ω × E) × E
local notation "Δ" => ((Ω × Ξ) × E) × E
local notation "W" => withLetter T (@id (β × Ξ))
local notation "Y" => (E₀ ∘ X ∘ (@Prod.fst Ω Ξ))
local notation "H" => (O ∘ (@Prod.fst β Ξ))
local notation "F" => (R ∘ (@Prod.snd β Ξ))
local notation "c₀" => cosine d₀ w r
local notation "dd" => d v.g

def switch (z : Δ) := (z.1.1.2,((z.1.1.1,z.1.2),z.2))

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ξ] [Nonempty Ξ] in
theorem switch_law : MeasurePreserving switch M₀ μ := by
  have he := Pilot.move_law ρ γ ν
  let e' : ((Ω × E) × E) × Ξ ≃ᵐ Δ :=
    ⟨⟨fun z => (((z.1.1.1,z.2),z.1.1.2),z.1.2),
      fun z => (((z.1.1.1,z.1.2),z.2),z.1.1.2),fun _ => rfl,fun _ => rfl⟩,
      ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd,
      ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd).prodMk measurable_fst.fst.snd⟩
  exact Measure.measurePreserving_swap.comp (he.symm e')

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ξ] [Nonempty Ξ] in
theorem switch_lp {Z : Φ → E} (hz : Measurable Z) (hi : MemLp (Z ∘ switch) 2 M₀) :
    MemLp Z 2 μ := by
  have hh := switch_law (m := m) ρ ν
  rw [← hh.map_eq]
  exact (memLp_map_measure_iff hz.aestronglyMeasurable hh.measurable.aemeasurable).mpr hi

set_option maxHeartbeats 650000 in
theorem product_amplitude {U V : Φ → E} {Z : Φ → A₀} (b : A₀ ≃ᵐ B × E)
    (hv : Valid v δ) (ht : 0 < τ) (hk : 0 ≤ K₀) (hC : p₀+τ = C v.g v.s)
    (hx : Measurable X) (hw : Measurable T) (ho : Measurable O) (hr : Measurable R)
    (hl : Measurable L) (hn : Measurable N) (ha : Measurable A)
    (hX : MemLp X 2 ρ) (hO : MemLp (O ∘ T) 2 ρ) (hR : MemLp R 2 ν)
    (hA : MemLp (A ∘ T) 2 ρ) (he : ∀ z, N (L z) = A z.1)
    (hscore : score ρ T X p₀ τ ≤ K₀*M v j i)
    (hdiff : (∫ z, ‖A (T z)-O (T z)‖^2 ∂ρ) ≤ (3*(√f.B+√j.eB))^2)
    (henergy : (∫ z, ‖R z‖^2 ∂ν) = i.eB/v.g) (hzero : (∫ z, R z ∂ν) = 0)
    (hz : Measurable Z) (hu : Measurable U) (hv' : Measurable V)
    (h₀ : ∀ z : Δ, U (switch z) = diag e c₀ (clean τ Y z) + O (T z.1.1.1))
    (h₁ : ∀ z : Φ, V z = U z + R z.1)
    (h₂ : ∀ z : Δ, b (Z (switch z)) = side τ dd Y (L ∘ W) z) :
    v.a * (conditionalH μ V Z 1 - conditionalH μ U Z 1) ≤
      amplitude v f i j (6*((√K₀+3)+2)) (bSq d₀ w) (weight v (bSq d₀ w)) := by
  have hy : Measurable Y := E₀.continuous.measurable.comp (hx.comp measurable_fst)
  have hY : MemLp Y 2 κ :=
    (hX.comp_fst ν).continuousLinearMap_comp E₀.toContinuousLinearEquiv.toContinuousLinearMap
  have hW : Measurable W := (hw.comp measurable_fst).prodMk measurable_snd
  have hg : N ∘ L ∘ W = (A ∘ T) ∘ Prod.fst := funext fun z => he (W z)
  have hh : MemLp (N ∘ L ∘ W) 2 κ := by rw [hg]; exact hA.comp_fst ν
  have hs : measuredScore κ Y W τ (1/C v.g v.s) ≤ K₀*M v j i := by
    rw [← hC,measured_eq κ hW hy hY]
    exact (turn_score ν E₀ hw hx hX p₀ ht measurable_id).trans hscore
  have hu₀ : MemLp U 2 μ := by
    apply switch_lp ρ ν hu
    rw [show U ∘ switch = _ from funext h₀]
    exact ((clean_lp Y κ τ hY).continuousLinearMap_comp (diag e c₀)).add
      (((hO.comp_fst ν).comp_fst γ).comp_fst γ)
  have hv₀ : MemLp V 2 μ := by
    rw [funext h₁]
    exact hu₀.add (hR.comp_fst _)
  have hN : ∀ z : Ω × Ξ, N (L (W z)) = A (T z.1) := fun z => he (W z)
  have hI : IndepFun (fun z => (Y z,H (W z),N (L (W z)))) (F ∘ W) κ := by
    simp_rw [hN]
    exact indepFun_prod ((E₀.continuous.measurable.comp hx).prodMk
      ((ho.comp hw).prodMk (ha.comp hw))) hr
  have hd : (∫ z, ‖N (L (W z))-H (W z)‖^2 ∂κ) ≤ (3*(√f.B+√j.eB))^2 := by
    simp_rw [hN]
    change (∫ z, ‖A (T z.1)-O (T z.1)‖^2 ∂κ) ≤ _
    rw [integral_fun_fst (fun z => ‖A (T z)-O (T z)‖^2),probReal_univ,one_smul]
    exact hdiff
  have hr₀ : (∫ z, F (W z) ∂κ) = 0 := by
    change (∫ z, R z.2 ∂κ) = _
    rw [integral_fun_snd R,hzero,smul_zero]
  have hr₁ : (∫ z, ‖F (W z)‖^2 ∂κ) = i.eB/v.g := by
    change (∫ z, ‖R z.2‖^2 ∂κ) = _
    rw [integral_fun_snd (fun z => ‖R z‖^2),probReal_univ,one_smul,henergy]
  have hp := switch_law (m := m) ρ ν
  refine (actual_amplitude d₀ w r e κ μ Y W H F L N b hv ht hk hy hW
    (ho.comp measurable_fst) (hr.comp measurable_snd) hl hn hY (hO.comp_fst ν) (hR.comp_snd ρ)
    hh hs hd hr₁ hI hr₀ hz hu hv' hu₀ hv₀ ?_ ?_).2.2
  · erw [← hp.map_eq,Measure.map_map (hu.prodMk (b.measurable.comp hz)) hp.measurable]
    refine congrArg (Measure.map · M₀) (funext fun z => Prod.ext ?_ (h₂ z))
    change U (switch z) = _
    rw [physical,zero_smul,add_zero,h₀]
    rfl
  · erw [← hp.map_eq,Measure.map_map (hv'.prodMk (b.measurable.comp hz)) hp.measurable]
    refine congrArg (Measure.map · M₀) (funext fun z => Prod.ext ?_ (h₂ z))
    change V (switch z) = _
    rw [physical,one_smul,h₁,h₀]
    rfl

end Six.OutputError.Reading
