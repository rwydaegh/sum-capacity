import Six.MeanDegradeAxis
import Six.MeanDegradeMarginal
import Six.WeakPartnerRealSignal
import Six.DirectSimOriginalLow

/-! The projection used in the physical high observation is a
permutation. Undo it after sampling the fresh noise and scaling by
the inverse square root of the total variance. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real AngleGeometry
  Comparison FrameBridge Frames FrameLabel WeakPartnerReal FrameClean CrossWeak
open scoped Classical RealInnerProductSpace

section Isometry
variable {n m : ℕ} (φ : Space m ≃ₗᵢ[ℝ] Space n) (b : Heats)
    (μ : Measure (Space n)) [IsProbabilityMeasure μ]

theorem ordered_heat :
    MeasurePreserving (fun z => φ ((√b.q)⁻¹ • z))
      (((μ.map (fun z => √(exp 1*b.ell) • φ.symm z)).prod (normal m b.d)).map
        (fun z => z.1 + z.2)) (highWord μ b) := by
  let c := √(exp 1*b.ell)
  have he : Measurable (fun z => c • φ.symm z) := φ.symm.continuous.measurable.const_smul c
  have hm : Measurable (fun z => φ ((√b.q)⁻¹ • z)) := by fun_prop
  have hp := (MeasurePreserving.id μ).prod (normal_map φ b.d)
  have h := Measure.map_prod_map μ (normal m b.d) he measurable_id
  rw [Measure.map_id] at h
  refine ⟨hm,?_⟩
  erw [h,Measure.map_map hm (measurable_fst.add measurable_snd),
    Measure.map_map (hm.comp (measurable_fst.add measurable_snd)) (he.prodMap measurable_id),
    highWord,heat_eq, ← hp.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) hp.measurable]
  congr 1
  funext z
  change φ ((√b.q)⁻¹ • (c • φ.symm z.1 + z.2)) =
    (√b.q)⁻¹ • (c • z.1 + φ z.2)
  rw [map_smul,map_add,map_smul,LinearIsometryEquiv.apply_symm_apply]

end Isometry

section Geometry
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)
local notation "I" => Fintype.card (parts d w (!j))
local notation "J" => Fintype.card (active d w j ⊕ Fin (Fintype.card (AngleTerminal.indices d w)))

def highOrder : Fin I ≃ Fin J :=
  Equiv.ofBijective (positions d w j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(positions d w j).injective,by
      rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,
        part_count,Bool.not_not]⟩)

def highArrange : Space I ≃ₗᵢ[ℝ] Space J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (highOrder d w j)

theorem project_eq (b : Heats) :
    WeakPartnerReal.project (positions d w j) b =
      fun z => √(exp 1*b.ell) • (highArrange d w j).symm z := by
  funext z
  rw [WeakPartnerReal.project,highArrange,LinearIsometryEquiv.piLpCongrLeft_symm]
  ext i
  rfl

end Geometry

section Measured
variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)

local notation "e" => T.disclosure.experiment
local notation "A" => highAxis d w j
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (DirectSim.weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)
local notation "R" => HeatBlocks.gaussian (DirectSim.basis l) (DirectSim.weakHeat d w j v k b)
local notation "H" => normal m b.d
local notation "G" => normal p (1-k.θ)
local notation "Y" => T.originalPair ξ a c
local notation "X" => T.originalX ξ a c
local notation "φ" => highArrange d w j

theorem warm_original (hz : Measurable ξ)
    (hξ : ∀ ω i, ⟪A i, ξ ω⟫ = (e).noise ω i) :
    MeasurePreserving (fun z => φ ((√b.q)⁻¹ • (X z).2))
      (T.originalBase b) (highWord (original e k v A) b) := by
  have hs : MeasurePreserving (fun z => z.1.2) (((R).prod H).prod G) H :=
    measurePreserving_snd.comp measurePreserving_fst
  have hy : MeasurePreserving (fun z => (Y z).2) (e).law
      ((original e k v A).map (fun z => √(exp 1*b.ell) • (φ).symm z)) := by
    refine ⟨(T.original_meas ξ a c hz).snd,?_⟩
    rw [← project_eq]
    exact T.projected_law ξ b hξ
  have hp := ((measurable_fst.add measurable_snd).measurePreserving _).comp (hy.prod hs)
  exact (ordered_heat (n := Fintype.card (active d w j ⊕ Fin (e).dim)) φ b (original e k v A)).comp hp

end Measured
end Six.MeanDegrade
