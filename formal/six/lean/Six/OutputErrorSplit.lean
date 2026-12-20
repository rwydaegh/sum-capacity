import Six.OutputErrorPosterior
import Six.OutputErrorReference
import Six.LowAxes

/-! # The common coupling of the clean and disclosed pilot

Split the standard pilot noise into low and high components. A new
noise on the high components gives their later heat while leaving
the low observation unchanged.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Real
  FrameLabel FineRotation LowAxes
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : OrthonormalBasis ι ℝ (Space n)) (S : Finset ι)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (X : Ω → Space n) {τ d : ℝ}

local notation "E" => Space n
local notation "U" => Space (Fintype.card (Sᶜ : Finset ι))
local notation "V" => Space (Fintype.card S)
local notation "F" => LowAxes.split e S
local notation "γ" => stdGaussian E
local notation "η" => stdGaussian U
local notation "δ" => stdGaussian V

def combined (z : Ω × E) := X z.1 + z.2

def later (d : ℝ) (z : (Ω × E) × E) :=
  combined X z.1 + diag e (fun i => if i ∈ S then √d else 0) z.2

def loData (τ : ℝ) (z : Ω × U) := FrameLabel.project e Sᶜ (X z.1) + √τ • z.2

def hiData (z : Ω × U) := FrameLabel.project e S (X z.1)

def normalizedPilot (t : ℝ) (z : E) := (inverseDev t • (F z).2,(F z).1)

def unscalePilot (t : ℝ) (z : V × U) := (F).symm (z.2,√t • z.1)

theorem normalized_meas (t : ℝ) : Measurable (normalizedPilot e S t) :=
  ((F).measurable.snd.const_smul (inverseDev t)).prodMk (F).measurable.fst

theorem unscale_meas (t : ℝ) : Measurable (unscalePilot e S t) :=
  (F).symm.measurable.comp (measurable_snd.prodMk (measurable_fst.const_smul (√t)))

theorem unscale_eq (ht : 0 < τ) (z : E) :
    unscalePilot e S τ (normalizedPilot e S τ z) = z := by
  simp only [unscalePilot,normalizedPilot,inverseDev,smul_inv_smul₀ (sqrt_pos.mpr ht).ne',
    Prod.mk.eta,MeasurableEquiv.symm_apply_apply]

theorem split_noise (d : ℝ) (z : E) :
    F (diag e (fun i => if i ∈ S then √d else 0) z) = (0,√d • (F z).2) := by
  refine Prod.ext ?_ ?_
  · ext i
    let j := (Fintype.equivFin (↥(Sᶜ : Finset ι))).symm i
    change ⟪e j.val,diag e _ z⟫ = 0
    rw [diag_inner,ite_eq_right (Finset.mem_compl.mp j.property),zero_mul]
  · ext i
    let j := (Fintype.equivFin S).symm i
    change ⟪e j.val,diag e _ z⟫ = √d * ⟪e j.val,z⟫
    rw [diag_inner,ite_eq_left j.property]

def scaleSample (τ : ℝ) (z : Ω × E) := (z.1,√τ • z.2)

theorem scale_sample_law (τ : ℝ) :
    MeasurePreserving (scaleSample τ) (ρ.prod γ) (ρ.prod (normal n τ)) :=
  (MeasurePreserving.id ρ).prod
    (show MeasurePreserving (fun z : E => √τ • z) γ (normal n τ) from
      ⟨measurable_id.const_smul (√τ),rfl⟩)

def separate (z : Ω × E) := ((z.1,(F z.2).1),(F z.2).2)

theorem separate_law :
    MeasurePreserving (separate e S) (ρ.prod γ) ((ρ.prod η).prod δ) :=
  (measurePreserving_prodAssoc ρ η δ).symm.comp ((MeasurePreserving.id ρ).prod (standard e S))

def separateLater (τ d : ℝ) (z : (Ω × E) × E) :=
  ((z.1.1,(F z.1.2).1),(noises τ d ((F z.1.2).2,(F z.2).2)).1)

theorem later_law (ht : 0 < τ) (hd : 0 < d) :
    MeasurePreserving (separateLater e S τ d) ((ρ.prod γ).prod γ) ((ρ.prod η).prod δ) := by
  let b := EuclideanSpace.basisFun (Fin (Fintype.card S)) ℝ
  have hh : MeasurePreserving (fun z => (F z).2) γ δ :=
    measurePreserving_snd.comp (standard e S)
  have hz : MeasurePreserving (fun z => (noises τ d z).1) ((δ).prod δ) δ :=
    measurePreserving_fst.comp (noises_law b ht hd)
  exact ((MeasurePreserving.id (ρ.prod η)).prod hz).comp
    ((measurePreserving_prodAssoc (ρ.prod η) δ δ).comp ((separate_law e S ρ).prod hh))

def pilotAt (τ t : ℝ) (z : (Ω × U) × V) :=
  (inverseDev t • hiData e S X z.1 + z.2,loData e S X τ z.1)

omit [MeasurableSpace Ω] in
theorem clean_eq (ht : 0 < τ) (z : Ω × E) :
    normalizedPilot e S τ (combined X (scaleSample τ z)) =
      pilotAt e S X τ τ (separate e S z) := by
  simp only [normalizedPilot,combined,scaleSample,separate,pilotAt,hiData,loData,
    split_apply,map_add,map_smul,smul_add,inverseDev,inv_smul_smul₀ (sqrt_pos.mpr ht).ne']

omit [MeasurableSpace Ω] in
theorem later_eq (τ d : ℝ) (z : (Ω × E) × E) :
    normalizedPilot e S (τ+d) (later e S X d (scaleSample τ z.1,z.2)) =
      pilotAt e S X τ (τ+d) (separateLater e S τ d z) := by
  rw [normalizedPilot,later,split_add,split_noise]
  simp only [combined,scaleSample,separateLater,pilotAt,hiData,loData,
    split_apply,map_add,map_smul,Prod.snd_add,Prod.fst_add,add_zero,noises,
    inverseDev,smul_add,smul_smul,add_assoc]
  have ha : (√(τ+d))⁻¹ * √τ = √τ / √(τ+d) := by rw [div_eq_inv_mul]
  have hb : (√(τ+d))⁻¹ * √d = √d / √(τ+d) := by rw [div_eq_inv_mul]
  rw [ha,hb]

end Six.OutputError.Pilot
