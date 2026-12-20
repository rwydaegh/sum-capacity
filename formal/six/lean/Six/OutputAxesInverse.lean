import Six.OutputAxesPrime

/-! The inverse rotation uses the plus sign on the opposite high
reading. On an unpaired line its coefficient is zero, so the missing
partner can be filled with zero. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel FrameLabel Frames Comparison PilotCharge TerminalRows Finset
  MeanDegrade FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "I" => Frames.active d w j
local notation "J" => Frames.active d w (!j)
local notation "H" => parts d w j
local notation "h" => Fintype.card H
local notation "r" => Fintype.card (parts d w (!j))
local notation "m" => dimA x d w (!j) v
local notation "b" => MeanDegrade.count d w j
local notation "s₀" => OutputError.sine d w j
local notation "c₀" => OutputError.cosine d w j

def restBasis : OrthonormalBasis I ℝ (Space b) :=
  (EuclideanSpace.basisFun (Fin b) ℝ).reindex (Fintype.equivFin I).symm

theorem restBasis_inner (i : I) (z : Space b) :
    ⟪restBasis d w j i,z⟫ = z (Fintype.equivFin I i) := by
  simp only [restBasis,OrthonormalBasis.reindex_apply,EuclideanSpace.basisFun_inner,Equiv.symm_symm]

private def otherPlane (i : I) (hp : paired w i.val.val = true) : ↥(J) :=
  ⟨i.val,mem_filter.mpr ⟨mem_univ _,by simp [hp]⟩⟩

private def pairedCoord (z : Space h) (i : I) :=
  if hp : paired w i.val.val = true then
    z (Fintype.equivFin H (highSlot d w j (otherPlane d w j i hp)))
  else 0

def pairedPart : Space h →ₗ[ℝ] Space b where
  toFun z := WithLp.toLp 2 (fun i => pairedCoord d w j z ((Fintype.equivFin I).symm i))
  map_add' u t := by
    ext i
    simp only [pairedCoord,PiLp.add_apply]
    split <;> simp
  map_smul' a u := by
    ext i
    simp only [pairedCoord,PiLp.smul_apply,RingHom.id_apply]
    split <;> simp

theorem pairedPart_apply (z : Space n) (i : I) (hp : paired w i.val.val = true) :
    pairedPart d w j ((design d w j y v).part z) (Fintype.equivFin I i) =
      ⟪hi i.val.val (!j),z⟫ := by
  change pairedCoord d w j ((design d w j y v).part z)
    ((Fintype.equivFin I).symm (Fintype.equivFin I i)) = _
  rw [Equiv.symm_apply_apply]
  unfold pairedCoord
  rw [dite_eq_left hp]
  let k := otherPlane d w j i hp
  change ⟪FrameLabel.direct d w j ((Fintype.equivFin H).symm (Fintype.equivFin H
    (highSlot d w j k))).val,z⟫ = _
  rw [Equiv.symm_apply_apply]
  have hi' : highIndex d w j k ∈ DirectSim.weak d w j :=
    mem_filter.mpr ⟨mem_univ _,high_index_tag d w j k⟩
  change ⟪FrameLabel.direct d w j (highIndex d w j k),z⟫ = _
  rw [(DirectSim.weak_geometry d w j _ hi').2.1,high_index_block]
  rfl

theorem inverse_coordinate (z : Space n) (i : I) :
    ⟪hi i.val.val j,z⟫ =
      c₀ i * primeSignal y d w j v z (Fintype.equivFin I i) +
      s₀ i * pairedPart d w j ((design d w j y v).part z) (Fintype.equivFin I i) := by
  rw [primeSignal_apply]
  unfold OutputError.cosine OutputError.sine
  by_cases hp : paired w i.val.val = true
  · have hh := direct_lo_plane i.val.val hp (!j)
    rw [Bool.not_not] at hh
    rw [pairedPart_apply y d w j v z i hp,hh,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,add_comm]
  · have hh : Frames.s i.val.val = 0 ∧ Frames.c i.val.val = 1 := by
      have ha := (mem_filter.mp i.property).2
      generalize i.val.val = t at ha hp ⊢
      cases t with
      | line => exact ⟨rfl,rfl⟩
      | plane => simp [lineType,hp] at ha
    simp [direct_hi,hh.1,hh.2]

local notation "F" => cleanSplit x d w j v
local notation "G" => primeSplit x y d w j v
local notation "A" => lowSet y d w j v
local notation "e" => terminalAxes y (design d w j y v)

theorem inverse_rotation (o : Space r × Space m) :
    ((F) o).1 = diag (restBasis d w j) c₀ ((G) o).1 +
      diag (restBasis d w j) s₀ (pairedPart d w j ((G) o).2) := by
  obtain ⟨u,rfl⟩ := (highChange x y d w j v).surjective o
  obtain ⟨z,rfl⟩ := complement_onto e A u
  rw [primeSplit_apply,cleanSplit_apply,highChange_apply]
  apply (restBasis d w j).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    inner_add_right,diag_inner,diag_inner,restBasis_inner,restBasis_inner,restBasis_inner]
  refine Eq.trans (restSplit_left x d w j v z i) ?_
  exact inverse_coordinate y d w j v z i

open MeasureTheory ProbabilityTheory

private theorem paired_inner (z : Space h) (i : I) :
    ⟪restBasis d w j i,pairedPart d w j z⟫ = pairedCoord d w j z i := by
  rw [restBasis_inner]
  change pairedCoord d w j z ((Fintype.equivFin I).symm (Fintype.equivFin I i)) = _
  rw [Equiv.symm_apply_apply]

theorem paired_noise :
    (∫ z, ‖diag (restBasis d w j) s₀ (pairedPart d w j z)‖^2
      ∂stdGaussian (Space h)) ≤ Frames.B d w := by
  let e₀ := EuclideanSpace.basisFun (Fin h) ℝ
  have ha (i : I) :
      Integrable (fun z => (pairedCoord d w j z i)^2) (stdGaussian (Space h)) ∧
      (∫ z, (pairedCoord d w j z i)^2 ∂stdGaussian (Space h)) ≤ 1 := by
    by_cases hp : paired w i.val.val = true
    · let u := Fintype.equivFin H (highSlot d w j (otherPlane d w j i hp))
      have he (z) : pairedCoord d w j z i = ⟪e₀ u,z⟫ := by
        rw [pairedCoord,dite_eq_left hp,EuclideanSpace.basisFun_inner]
      simp_rw [he]
      exact ⟨(HeatBlocks.noise_lp e₀ u).integrable_sq,(HeatBlocks.noise_second e₀ u).le⟩
    · simp [pairedCoord,hp]
  simp_rw [← (restBasis d w j).sum_sq_inner_right,diag_inner,paired_inner,mul_pow]
  rw [integral_finsetSum,← OutputError.sine_sum d w j]
  · apply sum_le_sum
    intro i _
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) (ha i).2
  · exact fun i _ => (ha i).1.const_mul _

theorem paired_length (z : Space h) :
    ‖pairedPart d w j z‖^2 ≤ ‖(partSplit d w j z).1‖^2 := by
  let S := univ.filter (fun i : I => paired w i.val.val = true)
  let f : ↥S ↪ Fin (MeanDegrade.count d w (!j)) :=
    ⟨fun i => Fintype.equivFin J (otherPlane d w j i.val (mem_filter.mp i.property).2),by
      intro i k he
      exact Subtype.ext (Subtype.ext (congrArg (fun u : J => u.val) ((Fintype.equivFin J).injective he)))⟩
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map f))
    (f := fun a => ((partSplit d w j z).1 a)^2) (fun _ _ _ => sq_nonneg _)
  rw [sum_map] at hh
  rw [← (restBasis d w j).sum_sq_inner_right,EuclideanSpace.real_norm_sq_eq]
  simp_rw [paired_inner]
  refine le_trans (le_of_eq ?_) hh
  have hs : (∑ i : I, (pairedCoord d w j z i)^2) =
      ∑ i ∈ S, (pairedCoord d w j z i)^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hu : paired w i.val.val ≠ true :=
      fun hp => hi (mem_filter.mpr ⟨mem_univ _,hp⟩)
    simp [pairedCoord,hu]
  rw [hs,← S.sum_attach (fun i => (pairedCoord d w j z i)^2)]
  apply sum_congr rfl
  intro i _
  have hp := (mem_filter.mp i.property).2
  rw [pairedCoord,dite_eq_left hp,partSplit,split_left]
  let a := otherPlane d w j i.val hp
  change _ = (z (Fintype.equivFin H (highSlot d w j
    ((Fintype.equivFin J).symm (Fintype.equivFin J a)))))^2
  rw [Equiv.symm_apply_apply]

end Six.OutputSecond
