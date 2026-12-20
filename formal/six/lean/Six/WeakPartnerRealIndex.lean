import Six.DirectSimIndex
import Six.HighInsert

/-! The terminal word lists the pilot axes first and the common axes
second. The high observation interleaves them in the order of the
frame. The embedding below gives this order, including empty blocks. -/

noncomputable section
namespace Six.WeakPartnerReal

open Letters.Channel Finset Frames FrameBridge FrameLabel DirectSim HighShared AngleGeometry
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)

local notation "A" => active d w j
local notation "E" => AngleTerminal.indices d w
local notation "U" => parts d w (!j)
local notation "H" => FrameCleanRef.shared d w (!j)
local notation "m" => Fintype.card U
local notation "p" => Fintype.card E
local notation "I" => ↥(A) ⊕ Fin p
local notation "J" => idx d w (!j)
local notation "F" => FrameLabel.direct d w (!j)

theorem private_axis (i : Fin m) (hi : i ∉ H) :
    ∃ a : ↥A, F ((Fintype.equivFin U).symm i).val = highAxis d w j a := by
  have hh := mem_compl.mpr hi
  rw [FrameCleanRef.shared_compl] at hh
  let r := (Fintype.equivFin U).symm i
  have hr : r.val ∈ weak d w (!j) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2⟩
  have h := weak_geometry d w (!j) r.val hr
  rw [Bool.not_not] at h
  exact ⟨⟨r.val.1,h.1⟩,h.2.1⟩

theorem common_axis_index (i : Fin m) (hi : i ∈ H) : ∃ a : Fin p, J a = i := by
  rw [← HighShared.image] at hi
  obtain ⟨a,_,he⟩ := mem_map.mp hi
  exact ⟨a,he⟩

def coordinate (i : Fin m) : I :=
  if hi : i ∈ H then Sum.inr (common_axis_index d w j i hi).choose
  else Sum.inl (private_axis d w j i hi).choose

theorem coordinate_injective : Function.Injective (coordinate d w j) := by
  intro i r h
  unfold coordinate at h
  split at h <;> split at h
  · next hi hr =>
      have he := Sum.inr.inj h
      rw [← (common_axis_index d w j i hi).choose_spec,
        ← (common_axis_index d w j r hr).choose_spec,he]
  · contradiction
  · contradiction
  · next hi hr =>
      have he := Sum.inl.inj h
      apply (Fintype.equivFin U).symm.injective
      apply Subtype.ext
      apply (F).orthonormal.linearIndependent.injective
      rw [(private_axis d w j i hi).choose_spec,(private_axis d w j r hr).choose_spec,he]

def positions : Fin m ↪ Fin (Fintype.card (I)) :=
  (⟨coordinate d w j,coordinate_injective d w j⟩ : Fin m ↪ (I)).trans
    (Fintype.equivFin (I)).toEmbedding

theorem read_pack (u : V A) (z : Space p) (i : Fin m) :
    AngleBridge.select (positions d w j) (AngleTerminal.pack u z) i =
      Sum.elim (⇑u) (⇑z) (coordinate d w j i) := by
  change Sum.elim (⇑u) (⇑z) ((Fintype.equivFin (I)).symm
    (Fintype.equivFin (I) (coordinate d w j i))) = _
  rw [Equiv.symm_apply_apply]

end Six.WeakPartnerReal
