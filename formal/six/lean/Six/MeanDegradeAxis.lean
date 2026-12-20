import Six.DirectSimIndex
import Six.MeanDegradeEntrance

/-! Match the coordinates of the direct frame with the sender's active
planes. A high pilot reading is indexed by the same plane as the
opposite sender's weak reading. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison FrameLabel Finset
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)

def bothLow := univ.filter (fun i => Frames.tag d w i = (false,false))

theorem low_card : Fintype.card (bothLow d w) = k₀ d w := by
  rw [Fintype.card_coe,bothLow,card_filter,k₀,Frames.count]

theorem weak_card : Fintype.card (DirectSim.weak d w j) =
    Fintype.card (active d w (!j)) := by
  rw [Fintype.card_coe,Fintype.card_coe,active_card,DirectSim.weak,card_filter]
  cases j <;> rfl

def activeEquiv : ↥(DirectSim.weak d w j) ≃ ↥(active d w (!j)) :=
  Equiv.ofBijective (DirectSim.block d w j)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(DirectSim.block d w j).injective,weak_card d w j⟩)

theorem part_count : Fintype.card (parts d w j) =
    Fintype.card (active d w (!j)) + Fintype.card (AngleTerminal.indices d w) := by
  rw [← weak_card,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    parts,DirectSim.weak,AngleTerminal.indices,card_filter,card_filter,card_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨a,b⟩ := Frames.tag d w i
  cases j <;> cases a <;> cases b <;> decide

theorem pilot_count : Fintype.card (↥((parts d w j)ᶜ : Finset d.Index)) =
    Fintype.card (active d w j) + Fintype.card (bothLow d w) := by
  have hw := weak_card d w (!j)
  rw [Bool.not_not] at hw
  have he : (parts d w j)ᶜ = univ.filter (fun i => i ∉ parts d w j) := by ext; simp
  rw [← hw,he,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,DirectSim.weak,bothLow,
    card_filter,card_filter,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [parts,mem_filter,mem_univ,true_and]
  obtain ⟨a,b⟩ := Frames.tag d w i
  cases j <;> cases a <;> cases b <;> decide

def highIndex : ↥(active d w (!j)) → d.Index :=
  fun i => ((activeEquiv d w j).symm i).val

theorem high_index_tag (i : active d w (!j)) :
    Frames.tag d w (highIndex d w j i) = (j,!j) :=
  (mem_filter.mp ((activeEquiv d w j).symm i).property).2

theorem high_index_block (i : active d w (!j)) : (highIndex d w j i).1 = i.val :=
  congrArg Subtype.val ((activeEquiv d w j).apply_symm_apply i)

def directIndex : ↥(active d w j) → d.Index :=
  fun i => highIndex d w (!j) (by rw [Bool.not_not]; exact i)

theorem direct_index_tag (i : active d w j) :
    Frames.tag d w (directIndex d w j i) = (!j,j) := by
  cases j <;> exact high_index_tag _ _ _ _

theorem direct_index_block (i : active d w j) : (directIndex d w j i).1 = i.val := by
  cases j <;> exact high_index_block _ _ _ _

end Six.MeanDegrade
