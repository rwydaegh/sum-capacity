import Six.MeanDegradeMaps

/-! Lift the subset of terminal coordinates to the stacked word.
The subset and its complement may acquire a different enumeration.
The changes of order are linear isometries. -/

noncomputable section
namespace Six.SyncHot

open Letters.Channel Finset FrameLabel PilotCharge SyncJoin
open scoped Classical RealInnerProductSpace

variable {n m : ℕ} (A : Finset (Fin n ⊕ Fin m))

def lowPositions : Finset (Fin (n+m)) := A.map finSumFinEquiv.toEmbedding

theorem lowPositions_right (hA : ∀ i, Sum.inr i ∉ A) (i : Fin m) :
    Fin.natAdd n i ∉ lowPositions A := by
  rw [lowPositions,mem_map_equiv,finSumFinEquiv_symm_apply_natAdd]
  exact hA i

theorem position_mem (i : Fin n ⊕ Fin m) :
    i ∈ A ↔ finSumFinEquiv i ∈ lowPositions A := by
  rw [lowPositions,mem_map_equiv,Equiv.symm_apply_apply]

theorem position_compl (i : Fin n ⊕ Fin m) :
    i ∈ Aᶜ ↔ finSumFinEquiv i ∈ (lowPositions A)ᶜ := by
  rw [mem_compl,mem_compl,position_mem]

variable (S : Finset (Fin (n+m))) (h : ∀ i, i ∈ A ↔ finSumFinEquiv i ∈ S)

def indexChange (h : ∀ i, i ∈ A ↔ finSumFinEquiv i ∈ S) :
    Fin (Fintype.card A) ≃ Fin (Fintype.card S) :=
  ((Fintype.equivFin A).symm.trans (Equiv.subtypeEquiv finSumFinEquiv h)).trans
    (Fintype.equivFin S)

def unnumber (h : ∀ i, i ∈ A ↔ finSumFinEquiv i ∈ S) :
    Space (Fintype.card S) ≃ₗᵢ[ℝ] Space (Fintype.card A) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (indexChange A S h).symm

theorem unnumber_coord (z : Space (n+m)) (i : Fin (Fintype.card A)) :
    unnumber A S h (project (axes (n+m)) S z) i =
      z (finSumFinEquiv ((Fintype.equivFin A).symm i).val) := by
  let r : ↥S := Equiv.subtypeEquiv finSumFinEquiv h ((Fintype.equivFin A).symm i)
  change ⟪axes (n+m) ((Fintype.equivFin S).symm (Fintype.equivFin S r)).val,z⟫ = _
  rw [Equiv.symm_apply_apply,axes,EuclideanSpace.basisFun_inner]
  rfl

variable {q : ℕ} (x : Word q) (d : Design x)

theorem stacked (z : Space (d.dimK+d.dimV)) :
    ∃ y : Space q, stack (d.pilot y) (d.part y) = z := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (pack d.dimK d.dimV).surjective z
  obtain ⟨y,hy⟩ := (coordinates x d).surjective (WithLp.toLp 2 (a,b))
  have he : (d.pilot y,d.part y) = (a,b) := congrArg WithLp.ofLp hy
  exact ⟨y,congrArg (pack d.dimK d.dimV) he⟩

theorem unnumber_project (B : Finset (Fin d.dimK ⊕ Fin d.dimV))
    (U : Finset (Fin (d.dimK+d.dimV))) (hb : ∀ i, i ∈ B ↔ finSumFinEquiv i ∈ U)
    (y : Space q) :
    unnumber B U hb (project (axes (d.dimK+d.dimV)) U (stack (d.pilot y) (d.part y))) =
      project (terminalAxes x d) B y := by
  ext i
  rw [unnumber_coord]
  change stack _ _ (finSumFinEquiv ((Fintype.equivFin B).symm i).val) =
    ⟪terminalAxes x d ((Fintype.equivFin B).symm i).val,y⟫
  cases ((Fintype.equivFin B).symm i).val with
  | inl a => rw [finSumFinEquiv_apply_left,stack_left,terminalAxes_inl]
  | inr b => rw [finSumFinEquiv_apply_right,stack_right,terminalAxes_inr]

end Six.SyncHot
