import Six.SyncHotReorderIndex
import Six.MeanDegradeLow
import Six.MeanDegradeDrawn
import Six.SyncJoinAxes

/-! The selected pilot positions are all common low axes. On those
positions both the reference power and the extra heat are constant. -/

noncomputable section
namespace Six.SyncHot

open Letters.Channel Finset FrameLabel PilotCharge Comparison SyncJoin MeanDegrade
open scoped Classical

theorem lowPositions_subset {n m : ℕ} (A : Finset (Fin n ⊕ Fin m))
    (hA : ∀ i, Sum.inr i ∉ A) : lowPositions A ⊆ lows n m := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  cases a with
  | inl a => exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
  | inr a => exact False.elim (hA a ha)

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)
    (k : Constants) (v : Reference) (b : Heats)

local notation "p" => pilotSize d w j
local notation "m" => highSize d w j
local notation "L" => TerminalRows.lowSet x d w j v
local notation "R" => FramePilotRef.powerAt x d w j v (FramePilotRef.power d w j v)

theorem low_slot (i : Fin p) (hi : Fin.castAdd m i ∈ lowPositions L) :
    ∃ a : Fin (lowSize d w), slots d w j (.inr a) = i := by
  have hl : Sum.inl i ∈ L := (position_mem L (Sum.inl i)).mpr hi
  obtain ⟨a,ha⟩ := (lowOrder d w j x v).surjective ⟨Sum.inl i,hl⟩
  have he : Sum.inl (β := Fin m) (slots d w j (.inr a)) = Sum.inl i :=
    congrArg Subtype.val ha
  exact ⟨a,Sum.inl.inj he⟩

theorem target (s : Setup p m) (τ : ℝ)
    (hP : s.P = fun i => (R) i + k.θ)
    (ht : s.t = fun i => noises d w j k v b i + 2*τ) :
    lowPositions L ⊆ lows p m ∧
    ∀ i : Fin p, Fin.castAdd m i ∈ lowPositions L →
      s.P i = v.p + k.θ ∧ s.t i = v.g * PhasePrice.CL v.p + 2*τ := by
  refine ⟨lowPositions_subset L (TerminalRows.selected x d w j v),?_⟩
  intro i hi
  obtain ⟨a,rfl⟩ := low_slot x d w j v i hi
  rw [hP,ht]
  exact ⟨congrArg (· + k.θ) (common_power d w j x v a),
    congrArg (· + 2*τ) (noise_l d w j k v b a)⟩

end Six.SyncHot
