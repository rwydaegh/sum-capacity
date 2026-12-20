import Six.MeanDegradeOrder
import Six.MeanDegradePerm

/-! Arrange the opposite sender's weak and common-low readings in
receiver order. On each weak coordinate the variance after scaling
is the original unit noise plus the extra heat in that same plane. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real FrameBridge Frames
  Comparison FrameLabel Finset SyncJoin HeatBlocks PhasePrice TerminalRows
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (k : Constants) (v : Reference) (b : Heats)

local notation "K" => (parts d w j)ᶜ
local notation "m" => Fintype.card (bothLow d w)
local notation "I" => active d w (!j)
local notation "a" => count d w (!j)
local notation "C" => DirectSim.weak d w j
local notation "c" => Fintype.card C
local notation "D" => design d w j x v
local notation "L" => lowSet x d w j v
local notation "l" => Fintype.card L

def weakOrder : Fin c ≃ Fin a :=
  ((Fintype.equivFin C).symm.trans (activeEquiv d w j)).trans (Fintype.equivFin I)

def weakMap : Space c ≃ₗᵢ[ℝ] Space a :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (weakOrder d w j)

theorem weak_map (z : Space c) (i : Fin a) :
    weakMap d w j z i = z ((weakOrder d w j).symm i) := rfl

theorem weak_variance {δ : ℝ} (hv : Valid v δ) (i : Fin a) :
    v.g*DirectSim.weakHeat d w j v k b ((weakOrder d w j).symm i) =
      v.g + increment d w (!j) k v b i := by
  let z := (Fintype.equivFin I).symm i
  have he : ((Fintype.equivFin C).symm ((weakOrder d w j).symm i)).val.1 = z.val := by
    change ((Fintype.equivFin C).symm ((Fintype.equivFin C)
      ((activeEquiv d w j).symm z))).val.1 = _
    rw [Equiv.symm_apply_apply]
    exact high_index_block d w j z
  rw [DirectSim.weakHeat,he,increment,P0,mul_div_cancel₀ _ hv.hg.ne']
  change v.g * (WeakNoise.variance k v b - v.s * sine d w (!j) i) = _
  ring

def lowAt (i : Fin m) : ↥(L) :=
  ⟨.inl (Fintype.equivFin ↥(K) (commonSlot d w j i)),mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,by
     change Frames.tag d w ((Fintype.equivFin ↥(K)).symm
       (Fintype.equivFin ↥(K) (commonSlot d w j i))).val = _
     rw [Equiv.symm_apply_apply,common_tag]⟩⟩

def lowOrder : Fin m ≃ ↥(L) :=
  Equiv.ofBijective (lowAt d w j x v) (by
    constructor
    · intro i j' h
      have hh := Sum.inl.inj (congrArg Subtype.val h)
      have hs := (Fintype.equivFin ↥(K)).injective hh
      exact (Fintype.equivFin (bothLow d w)).symm.injective
        (Subtype.ext (congrArg (fun z : ↥(K) => z.val) hs))
    · rintro ⟨i|i,h⟩
      · let z := (Fintype.equivFin ↥(K)).symm i
        have hz : z.val ∈ bothLow d w := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
        refine ⟨Fintype.equivFin (bothLow d w) ⟨z.val,hz⟩,Subtype.ext (congrArg Sum.inl ?_)⟩
        apply (Fintype.equivFin ↥(K)).symm.injective
        rw [Equiv.symm_apply_apply]
        apply Subtype.ext
        change ((Fintype.equivFin (bothLow d w)).symm
          (Fintype.equivFin (bothLow d w) ⟨z.val,hz⟩)).val = z.val
        rw [Equiv.symm_apply_apply]
      · exact False.elim (mem_filter.mp h).2)

def lowArrange : Space l ≃ₗᵢ[ℝ] Space m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((lowOrder d w j x v).trans (Fintype.equivFin L)).symm

theorem low_arrange (z : Space n) (i : Fin m) :
    lowArrange d w j x v (DirectSim.lowSignal d w j x v z) i =
      ⟪FrameLabel.direct d w j (commonSlot d w j i).val,z⟫ := by
  change ⟪PilotCharge.terminalAxes x D
    ((Fintype.equivFin L).symm (Fintype.equivFin L (lowAt d w j x v i))).val,z⟫ = _
  rw [Equiv.symm_apply_apply]
  change ⟪PilotCharge.terminalAxes x D
    (.inl (Fintype.equivFin ↥(K) (commonSlot d w j i))),z⟫ = _
  erw [PilotCharge.terminalAxes_inl]
  change ⟪FrameLabel.direct d w j ((Fintype.equivFin ↥(K)).symm
    (Fintype.equivFin ↥(K) (commonSlot d w j i))).val,z⟫ = _
  rw [Equiv.symm_apply_apply]

theorem weak_normal {δ : ℝ} (hv : Valid v δ) :
    MeasurePreserving (fun z => √v.g • weakMap d w j z)
      (gaussian (axes c) (DirectSim.weakHeat d w j v k b))
      (gaussian (axes a) (fun i => v.g+increment d w (!j) k v b i)) := by
  let M := weakMap d w j
  let B := DirectSim.weakHeat d w j v k b
  let S := fun i => v.g+increment d w (!j) k v b i
  have hm : Measurable M := M.continuous.measurable
  have hs : Measurable (fun z => √v.g • M z) := hm.const_smul (√v.g)
  refine ⟨hs,?_⟩
  rw [gaussian,gaussian,Measure.map_map hs (rootMap _ _).continuous.measurable,
    ← stdGaussian_map M,Measure.map_map (rootMap _ _).continuous.measurable hm]
  congr 1
  funext z
  ext i
  change (√v.g • weakMap d w j (rootMap (axes c) B z)) i =
    rootMap (axes a) S (weakMap d w j z) i
  rw [PiLp.smul_apply,smul_eq_mul,weak_map,root_apply,root_apply,weak_map,
    ← mul_assoc,← sqrt_mul hv.hg.le]
  exact congrArg (fun r : ℝ => √r * z ((weakOrder d w j).symm i))
    (weak_variance d w j k v b hv i)

end Six.MeanDegrade
