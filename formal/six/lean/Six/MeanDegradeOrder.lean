import Six.MeanDegradeAxis
import Six.SyncJoinPair
import Six.MeanDegradeMaps

/-! Explicit coordinate permutations. High coordinates are ordered
by active block, followed by shared axes. Pilot coordinates are ordered
by active block, followed by common low axes. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison FrameLabel Finset SyncJoin
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)

local notation "E" => AngleTerminal.indices d w
local notation "L" => bothLow d w
local notation "V" => parts d w j
local notation "K" => (parts d w j)ᶜ
local notation "I" => active d w j
local notation "J" => active d w (!j)
local notation "m" => Fintype.card L
local notation "q" => Fintype.card E

def highSlot (i : J) : ↥(V) :=
  ⟨highIndex d w j i,mem_filter.mpr ⟨mem_univ _,by rw [high_index_tag]; cases j <;> rfl⟩⟩

def sharedSlot (i : Fin q) : ↥(V) :=
  let c := (Fintype.equivFin E).symm i
  ⟨c.val,mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp c.property).2]; cases j <;> rfl⟩⟩

def partOrder : (↥(J) ⊕ Fin q) ≃ ↥(V) :=
  Equiv.ofBijective (Sum.elim (highSlot d w j) (sharedSlot d w j))
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      refine ⟨?_,by rw [Fintype.card_sum,Fintype.card_fin,part_count]⟩
      rintro (a|a) (b|b) h
      · have hb := congrArg (fun z : ↥(V) => z.val.1) h
        change (highIndex d w j a).1 = (highIndex d w j b).1 at hb
        rw [high_index_block,high_index_block] at hb
        exact congrArg Sum.inl (Subtype.ext hb)
      · have ht := congrArg (fun z : ↥(V) => Frames.tag d w z.val) h
        change Frames.tag d w (highIndex d w j a) =
          Frames.tag d w ((Fintype.equivFin E).symm b).val at ht
        rw [high_index_tag,(mem_filter.mp ((Fintype.equivFin E).symm b).property).2] at ht
        cases j <;> contradiction
      · have ht := congrArg (fun z : ↥(V) => Frames.tag d w z.val) h
        change Frames.tag d w ((Fintype.equivFin E).symm a).val =
          Frames.tag d w (highIndex d w j b) at ht
        rw [high_index_tag,(mem_filter.mp ((Fintype.equivFin E).symm a).property).2] at ht
        cases j <;> contradiction
      · exact congrArg Sum.inr ((Fintype.equivFin E).symm.injective
          (Subtype.ext (congrArg (fun z : ↥(V) => z.val) h)))))

def pilotSlot (i : Fin (count d w j)) : ↥(K) :=
  let c := (Fintype.equivFin I).symm i
  ⟨directIndex d w j c,mem_compl.mpr (by
    simp only [parts,mem_filter,mem_univ,true_and,direct_index_tag]
    cases j <;> decide)⟩

def commonSlot (i : Fin m) : ↥(K) :=
  let c := (Fintype.equivFin L).symm i
  ⟨c.val,mem_compl.mpr (by
    simp only [parts,mem_filter,mem_univ,true_and,(mem_filter.mp c.property).2]
    cases j <;> decide)⟩

theorem pilot_tag (i : Fin (count d w j)) :
    Frames.tag d w (pilotSlot d w j i).val = (!j,j) := direct_index_tag d w j _

theorem common_tag (i : Fin m) :
    Frames.tag d w (commonSlot d w j i).val = (false,false) :=
  (mem_filter.mp ((Fintype.equivFin L).symm i).property).2

def pilotOrder : (Fin (count d w j) ⊕ Fin m) ≃ ↥(K) :=
  Equiv.ofBijective (Sum.elim (pilotSlot d w j) (commonSlot d w j))
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      refine ⟨?_,by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pilot_count]⟩
      rintro (a|a) (b|b) h
      · have hb := congrArg (fun z : ↥(K) => z.val.1) h
        change (directIndex d w j ((Fintype.equivFin I).symm a)).1 =
          (directIndex d w j ((Fintype.equivFin I).symm b)).1 at hb
        rw [direct_index_block,direct_index_block] at hb
        exact congrArg Sum.inl ((Fintype.equivFin I).symm.injective (Subtype.ext hb))
      · have ht := congrArg (fun z : ↥(K) => Frames.tag d w z.val) h
        simp only [Sum.elim_inl,Sum.elim_inr,pilot_tag,common_tag] at ht
        cases j <;> contradiction
      · have ht := congrArg (fun z : ↥(K) => Frames.tag d w z.val) h
        simp only [Sum.elim_inl,Sum.elim_inr,pilot_tag,common_tag] at ht
        cases j <;> contradiction
      · exact congrArg Sum.inr ((Fintype.equivFin L).symm.injective
          (Subtype.ext (congrArg (fun z : ↥(K) => z.val) h)))))

end Six.MeanDegrade
