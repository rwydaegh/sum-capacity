import Six.FrameBridge

/-!
# Reference terms in the clean observation

In the direct frame the residual coordinates split into the other
sender's private axes and the common high axes. Only the latter receive
the positive reference variance.
-/

noncomputable section
namespace Six.FrameCleanRef

open Letters.Channel Finset Frames FrameCov FrameLabel Comparison PhasePrice FrameBridge
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference)

def shared : Finset (Fin (Fintype.card (parts d w j))) :=
  univ.filter fun i => tag d w ((Fintype.equivFin (parts d w j)).symm i).val = (true,true)

theorem shared_card : (shared d w j).card = nE d w := by
  rw [shared, card_filter, ← Equiv.sum_comp (Fintype.equivFin (parts d w j))
    (fun i => if tag d w ((Fintype.equivFin (parts d w j)).symm i).val = (true,true)
      then 1 else (0 : ℕ))]
  simp only [Equiv.symm_apply_apply]
  refine Eq.trans ((parts d w j).sum_attach
    (fun i => if tag d w i = (true,true) then 1 else (0 : ℕ))) ?_
  unfold nE Frames.count
  refine sum_subset (subset_univ _) ?_
  intro i _ h
  have hn : tag d w i ≠ (true,true) := by
    intro ht
    exact h (by cases j <;> simp [parts, ht])
  simp [hn]

theorem reference (i : Fin (design d w j x v).dimV) :
    (design d w j x v).Q i = if i ∈ shared d w j then v.g * v.r else 0 := by
  change Fin (Fintype.card (parts d w j)) at i
  simp only [design, shared, Finset.mem_filter, Finset.mem_univ, true_and]

theorem coordinate (z : Space n) (i : Fin (Fintype.card (parts d w j))) :
    ⟪(design d w j x v).basis i, (design d w j x v).part z⟫ =
      ⟪FrameLabel.direct d w j ((Fintype.equivFin (parts d w j)).symm i).val, z⟫ := by
  change ⟪EuclideanSpace.basisFun (Fin (Fintype.card (parts d w j))) ℝ i,
    project (FrameLabel.direct d w j) (parts d w j) z⟫ = _
  rw [← OrthonormalBasis.repr_apply_apply]
  rfl

theorem selected (z : Space n) (p : Bool × Bool)
    (hp : (if j then p.1 else p.2) = true) :
    (∑ i ∈ univ.filter (fun i : Fin (Fintype.card (parts d w j)) =>
      tag d w ((Fintype.equivFin (parts d w j)).symm i).val = p),
      ⟪(design d w j x v).basis i, (design d w j x v).part z⟫^2) =
    ∑ i, if tag d w i = p then ⟪FrameLabel.direct d w j i, z⟫^2 else 0 := by
  simp_rw [coordinate]
  rw [sum_filter, ← Equiv.sum_comp (Fintype.equivFin (parts d w j))
    (fun i => if tag d w ((Fintype.equivFin (parts d w j)).symm i).val = p then
      ⟪FrameLabel.direct d w j ((Fintype.equivFin (parts d w j)).symm i).val, z⟫^2 else 0)]
  simp only [Equiv.symm_apply_apply]
  refine Eq.trans ((parts d w j).sum_attach
    (fun i => if tag d w i = p then ⟪FrameLabel.direct d w j i, z⟫^2 else 0)) ?_
  refine sum_subset (subset_univ _) ?_
  intro i _ h
  have hn : tag d w i ≠ p := by
    intro ht
    exact h (mem_filter.mpr ⟨mem_univ _, by rw [ht]; exact hp⟩)
  simp [hn]

theorem direct_false (i : d.Index) :
    FrameLabel.direct d w false i = Frames.second d (partner d w i) := by
  simp only [FrameLabel.direct, Bool.false_eq_true, ↓reduceIte,
    OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  rfl

theorem shared_sq (z : Space n) :
    (∑ i ∈ shared d w j, ⟪(design d w j x v).basis i, (design d w j x v).part z⟫^2) =
      ∑ i, ⟪AngleTerminal.shared d w j i, z⟫^2 := by
  unfold shared
  rw [selected d w j x v z (true,true) (by cases j <;> rfl),
    ← Equiv.sum_comp (Fintype.equivFin (AngleTerminal.indices d w))
      (fun i => ⟪AngleTerminal.shared d w j i, z⟫^2)]
  simp only [AngleTerminal.shared, Equiv.symm_apply_apply]
  rw [← sum_filter]
  refine Eq.trans ?_ ((AngleTerminal.indices d w).sum_attach
    (fun i => ⟪AngleTerminal.sharedAxis d w j i, z⟫^2)).symm
  refine sum_congr rfl fun i hi => ?_
  have h := (mem_filter.mp hi).2
  have hv := common_axis d w i (by rw [h])
  cases j
  · rw [direct_false]
    change ⟪Frames.second d (partner d w i), z⟫^2 = ⟪first d w i, z⟫^2
    rw [hv]
  · change ⟪first d w i, z⟫^2 = ⟪Frames.second d (partner d w i), z⟫^2
    rw [hv]

theorem shared_compl : (shared d w j)ᶜ = univ.filter (fun i : Fin (Fintype.card (parts d w j)) =>
      tag d w ((Fintype.equivFin (parts d w j)).symm i).val = (j,!j)) := by
    ext i
    have hu := (mem_filter.mp ((Fintype.equivFin (parts d w j)).symm i).property).2
    simp only [shared, mem_compl, mem_filter, mem_univ, true_and]
    generalize tag d w ((Fintype.equivFin (parts d w j)).symm i).val = t at hu ⊢
    obtain ⟨a,b⟩ := t
    cases j <;> cases a <;> cases b <;> simp_all

theorem other_sq (z : Space n) :
    (∑ i ∈ (shared d w j)ᶜ, ⟪(design d w j x v).basis i, (design d w j x v).part z⟫^2) =
      ∑ i, ⟪highAxis d w (!j) i, z⟫^2 := by
  rw [shared_compl, selected d w j x v z (j,!j) (by cases j <;> rfl)]
  cases j
  · simp_rw [direct_false]
    simpa only [Bool.not_false, Bool.not_true, ↓reduceIte, highAxis] using!
      active_sum d w true (fun _ b => ⟪b,z⟫^2)
  · simpa only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, highAxis, FrameLabel.direct] using!
      active_sum d w false (fun a _ => ⟪a,z⟫^2)

end Six.FrameCleanRef
