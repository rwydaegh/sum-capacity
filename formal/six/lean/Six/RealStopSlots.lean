import Six.RealStopAxes
import Six.RealStopKept

/-! The two kept subspaces of the matched frame. Evaluate their
dimensions and squared projections in the slot order used by the
synchronized comparison. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory Letters.Channel MeanDegrade Comparison FrameLabel Finset
open scoped Classical RealInnerProductSpace

private theorem slot_energy {ι : Type} [Fintype ι] {n a : ℕ} (e : OrthonormalBasis ι ℝ (Space n))
    (S : Finset ι) (h : a = S.card) (u : Space n) (y : Space a) (q : Fin a → ι)
    (hq : Function.Injective q) (hs : ∀ i, q i ∈ S) (hy : ∀ i, y i = ⟪e (q i),u⟫) :
    ‖y‖^2 = ∑ i ∈ S, ⟪e i,u⟫^2 := by
  let j : Fin a ≃ ↥S := Equiv.ofBijective (fun i => ⟨q i,hs i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ he => hq (congrArg Subtype.val he),by rw [Fintype.card_fin,Fintype.card_coe,h]⟩)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Eq.trans ?_ (S.sum_attach (fun i => ⟪e i,u⟫^2))
  change (∑ i, y i ^ 2) = ∑ t : ↥S, ⟪e t.val,u⟫^2
  rw [← Equiv.sum_comp j (fun i => ⟪e i.val,u⟫^2)]
  exact sum_congr rfl fun i _ => congrArg (· ^ 2) (hy i)

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (x : Word n) (v : Reference)

def tags (t : d.Index) := if i then (Frames.tag d w t).swap else Frames.tag d w t

def assigned (t : d.Index) : Option Bool :=
  if (tags d w i t).2 then some (tags d w i t).1 else none

local notation "a" => MeanDegrade.count d w i
local notation "l" => Fintype.card (bothLow d w)
local notation "Z" => tags d w i
local notation "A" => axes d w i x v
local notation "e" => FrameLabel.direct d w i

theorem private_card : a = (keptSet Z true).card := by
  rw [MeanDegrade.count,Fintype.card_coe,Frames.active_card,keptSet,card_filter]
  cases i
  · rfl
  · change Frames.count d w false true = _
    unfold Frames.count
    refine sum_congr rfl fun j _ => ?_
    simp only [tags,ite_true]
    obtain ⟨s,t⟩ := Frames.tag d w j
    cases s <;> cases t <;> decide

theorem common_card : l = (keptSet Z false).card := by
  rw [Fintype.card_coe,bothLow,keptSet,card_filter,card_filter]
  refine sum_congr rfl fun j _ => ?_
  cases i
  · rfl
  · simp [tags,Prod.swap_eq_iff_eq_swap]

theorem private_energy (u : Space n) :
    ‖(A u).1.1‖^2 = ∑ t ∈ keptSet Z true, ⟪e t,u⟫^2 := by
  refine slot_energy e _ (private_card d w i) u _ (fun j => (pilotSlot d w i j).val) ?_ ?_
    (axes_left d w i x v u)
  · intro j k h
    have hh : pilotSlot d w i j = pilotSlot d w i k := Subtype.ext h
    have he : pilotOrder d w i (.inl j) = pilotOrder d w i (.inl k) := hh
    exact Sum.inl.inj ((pilotOrder d w i).injective he)
  · intro j
    rw [keptSet,mem_filter,tags,pilot_tag]
    cases i <;> simp

theorem common_energy (u : Space n) :
    ‖(A u).1.2‖^2 = ∑ t ∈ keptSet Z false, ⟪e t,u⟫^2 := by
  refine slot_energy e _ (common_card d w i) u _ (fun j => (commonSlot d w i j).val) ?_ ?_
    (axes_low d w i x v u)
  · intro j k h
    have hh : commonSlot d w i j = commonSlot d w i k := Subtype.ext h
    have he : pilotOrder d w i (.inr j) = pilotOrder d w i (.inr k) := hh
    exact Sum.inr.inj ((pilotOrder d w i).injective he)
  · intro j
    rw [keptSet,mem_filter,tags,common_tag]
    cases i <;> simp

theorem assigned_card (q : Bool) :
    (univ.filter (fun t => assigned d w i t = some q)).card =
      if q then Frames.nE d w else if i then Frames.n₁ d w else Frames.n₂ d w := by
  rw [card_filter]
  cases q <;> cases i <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,Frames.nE,Frames.n₁,Frames.n₂,Frames.count] <;>
    refine sum_congr rfl fun t _ => ?_ <;>
    simp only [assigned,tags,Bool.false_eq_true,ite_true,ite_false] <;>
    obtain ⟨p,q⟩ := Frames.tag d w t <;> cases p <;> cases q <;> decide

theorem private_none (j : Fin a) :
    assigned d w i (pilotSlot d w i j).val = none := by
  unfold assigned tags
  rw [pilot_tag]
  cases i <;> rfl

theorem common_none (j : Fin l) :
    assigned d w i (commonSlot d w i j).val = none := by
  unfold assigned tags
  rw [common_tag]
  cases i <;> rfl

theorem pilot_eq {u y : Space n}
    (h : ∀ t, assigned d w i t = none → ⟪e t,u⟫ = ⟪e t,y⟫) :
    (A u).1 = (A y).1 := by
  apply Prod.ext
  · ext j
    rw [axes_left,axes_left,h _ (private_none d w i j)]
  · ext j
    rw [axes_low,axes_low,h _ (common_none d w i j)]

end Six.EntranceReal.Stop
