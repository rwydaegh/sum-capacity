import Six.OutputAxesPrime
import Six.OutputErrorCandidate

/-! Pair the interfering pilot and part in the coordinate order of
the direct active pilot. A coordinate without a partner is set to zero.
The sine coefficient on that coordinate vanishes. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel FrameLabel Frames Comparison PilotCharge Finset FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "I" => Frames.active d w j
local notation "J" => Frames.active d w (!j)
local notation "h" => Fintype.card (parts d w j)
local notation "b" => MeanDegrade.count d w j
local notation "m" => dimA x d w (!j) v
local notation "E" => primeArrange x d w (!j) v
local notation "e" => activeBasis x d w (!j) v

def partnerIndex (i : J) (hp : paired w i.val.val = true) : ↥(Frames.active d w j) :=
  ⟨i.val,mem_filter.mpr ⟨mem_univ _,by simp [hp]⟩⟩

def partnerCoord (z : Space b) (i : J) :=
  if hp : paired w i.val.val = true then
    z (Fintype.equivFin I (partnerIndex d w j i hp))
  else 0

def partnerBlock : Space b →ₗ[ℝ] Space (MeanDegrade.count d w (!j)) where
  toFun z := WithLp.toLp 2 (fun i => partnerCoord d w j z ((Fintype.equivFin J).symm i))
  map_add' u t := by
    ext i
    simp only [partnerCoord,PiLp.add_apply]
    split <;> simp
  map_smul' a u := by
    ext i
    simp only [partnerCoord,PiLp.smul_apply,RingHom.id_apply]
    split <;> simp

def activePartner : Space b →ₗ[ℝ] Space m :=
  (E).symm.toLinearEquiv.toLinearMap.comp (partnerBlock d w j)

def activePart : Space h →ₗ[ℝ] Space m where
  toFun z := (E).symm (partSplit d w j z).1
  map_add' z z' := by rw [partSplit,MeanDegrade.split_add,Prod.fst_add,map_add]
  map_smul' a z := by
    rw [RingHom.id_apply,← map_smul]
    congr 1

theorem activePart_norm (z : Space h) :
    ‖activePart x d w j v z‖ = ‖(partSplit d w j z).1‖ := (E).symm.norm_map _

private theorem arrange_inner (i : J) (z : Space (MeanDegrade.count d w (!j))) :
    ⟪e i,(E).symm z⟫ = z (Fintype.equivFin J i) := by
  have hh := congrArg (fun u => u (Fintype.equivFin J i)) ((E).apply_symm_apply z)
  unfold primeArrange at hh
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply] at hh
  exact hh

theorem activePartner_inner (i : J) (z : Space b) :
    ⟪e i,activePartner x d w j v z⟫ = partnerCoord d w j z i := by
  rw [show activePartner x d w j v z = (E).symm (partnerBlock d w j z) from rfl,arrange_inner]
  change partnerCoord d w j z ((Fintype.equivFin J).symm (Fintype.equivFin J i)) = _
  rw [Equiv.symm_apply_apply]

theorem activePart_inner (i : J) (z : Space h) :
    ⟪e i,activePart x d w j v z⟫ = (partSplit d w j z).1 (Fintype.equivFin J i) :=
  arrange_inner x d w j v i _

local notation "F" => design d w (!j) x v
local notation "G" => design d w j y v
local notation "u" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK F)) ℝ
local notation "A" => activeSet x d w (!j) v

private theorem inner_rotate {l : ℕ} (e' : OrthonormalBasis J ℝ (Space l))
    (i : J) (z z' : Space l) :
    ⟪e' i,OutputError.rotateWord d w (!j) e' z z'⟫ =
      OutputError.cosine d w (!j) i * ⟪e' i,z'⟫ -
      OutputError.sine d w (!j) i * ⟪e' i,z⟫ := by
  rw [OutputError.rotateWord,inner_sub_right,diag_inner,diag_inner]

private theorem read_eq {l : ℕ} (e' : OrthonormalBasis J ℝ (Space l)) {z z' : Space l}
    (h' : ∀ i, ⟪e' i,z⟫ = ⟪e' i,z'⟫) : z = z' := by
  apply e'.repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,h']

theorem active_rotation (z : Space n) :
    project u A ((F).pilot z) =
      OutputError.rotateWord d w (!j) e
        (activePartner x d w j v (primeSignal y d w j v z))
        (activePart x d w j v ((G).part z)) := by
  refine read_eq d w j e (fun i => ?_)
  refine (activeBasis_interference x d w (!j) v i z).trans ?_
  rw [inner_rotate]
  have he := (activePart_inner x d w j v i ((G).part z)).trans (partSplit_left y d w j v z i)
  rw [he,activePartner_inner]
  by_cases hp : paired w i.val.val = true
  · rw [partnerCoord,dite_eq_left hp,primeSignal_apply]
    rfl
  · have hh : OutputError.sine d w (!j) i = 0 := by
      have ha := (mem_filter.mp i.property).2
      unfold OutputError.sine
      generalize i.val.val = t at ha hp ⊢
      cases t with
      | line => rfl
      | plane => simp [lineType,hp] at ha
    rw [hh,zero_mul,zero_mul]
    rfl

end Six.OutputSecond
