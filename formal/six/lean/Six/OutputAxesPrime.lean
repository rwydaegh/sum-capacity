import Six.OutputAxesClean
import Six.OutputAxesAngles

/-! The second ordering of the same clean sample uses the interfering
word's own pilot and part. Only the common low coordinates are absent
from either ordering. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs FrameLabel Frames Comparison PilotCharge TerminalRows
  MeasureTheory Finset
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "I" => Frames.active d w j
local notation "r" => Fintype.card (parts d w (!j))
local notation "b" => MeanDegrade.count d w j
local notation "h" => Fintype.card (parts d w j)
local notation "m" => dimA x d w (!j) v
local notation "D" => design d w j y v
local notation "e" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK D)) ℝ
local notation "S" => activeSet y d w j v
local notation "A" => lowSet y d w j v
local notation "f" => terminalAxes y D
local notation "W" => project f (A)ᶜ
local notation "A'" => lowSet y d w (!j) v
local notation "f'" => terminalAxes y (design d w (!j) y v)

private theorem complement_norm (z : Space n) :
    ‖project f' (A')ᶜ z‖^2 = ‖(W) z‖^2 := by
  have he : ‖project f' A' z‖^2 = ‖project f A z‖^2 := by
    rw [project_energy,project_energy]
    refine (sum_low y d w (!j) v (fun u => ⟪u,z⟫^2)).trans
      (Eq.trans ?_ (sum_low y d w j v (fun u => ⟪u,z⟫^2)).symm)
    refine sum_congr rfl fun i _ => ?_
    by_cases ht : tag d w i = (false,false)
    · have hh := common_axis d w i (by rw [ht])
      cases j <;> simp only [Bool.not_false,Bool.not_true,FrameCleanRef.direct_false] <;>
        simp [FrameLabel.direct,hh]
    · simp only [ite_eq_right ht]
  have h₁ := FrameLabel.orthogonal f' A' z
  rw [he] at h₁
  exact add_right_cancel (h₁.trans (FrameLabel.orthogonal f A z).symm)

private theorem direct_norm (z : Space n) :
    ‖(design d w (!j) y v).part z‖^2 +
      ‖project (EuclideanSpace.basisFun (Fin (design d w (!j) y v).dimK) ℝ)
        (activeSet y d w (!j) v) ((design d w (!j) y v).pilot z)‖^2 = ‖(W) z‖^2 := by
  have hh := highChange_norm y y d w j v ((W) z)
  rw [highChange_apply] at hh
  exact hh

def primeArrange : Space (dimA y d w j v) ≃ₗᵢ[ℝ] Space b :=
  ((activeBasis y d w j v).reindex (Fintype.equivFin I)).repr

def primeSignal : Space n →ₗ[ℝ] Space b :=
  (primeArrange y d w j v).toLinearEquiv.toLinearMap.comp ((project e S).comp (D).pilot)

theorem primeSignal_apply (z : Space n) (i : I) :
    primeSignal y d w j v z (Fintype.equivFin I i) = ⟪lo i.val.val (!j),z⟫ := by
  change ((activeBasis y d w j v).reindex (Fintype.equivFin I)).repr
    (project e S ((D).pilot z)) (Fintype.equivFin I i) = _
  erw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply]
  exact activeBasis_lo y d w j v i z

private theorem prime_norm (z : Space n) :
    ‖primeSignal y d w j v z‖^2 + ‖(D).part z‖^2 = ‖(W) z‖^2 := by
  have hh := (primeArrange y d w j v).norm_map (project e S ((D).pilot z))
  refine (congrArg (fun u : ℝ => u^2 + ‖(D).part z‖^2) hh).trans ?_
  refine (add_comm _ _).trans (Eq.trans ?_ (complement_norm y d w j v z))
  cases j
  · exact direct_norm y d w true v z
  · exact direct_norm y d w false v z

private def primePair : PairChange W (primeSignal y d w j v) (D).part :=
  pairChange _ _ _ (complement_onto f A)
    ((highChange_size y y d w j v).trans (clean_total y d w j v)) (prime_norm y d w j v)

local notation "G" => highChange x y d w j v
local notation "J" => primePair y d w j v

def primeSplit : Space r × Space m ≃ᵐ Space b × Space h :=
  (G).symm.trans (J).equiv

local notation "F" => primeSplit x y d w j v

theorem primeSplit_apply (z : Space n) :
    (F) ((G) ((W) z)) = (primeSignal y d w j v z,(D).part z) := by
  change (J).equiv ((G).symm ((G) ((W) z))) = _
  rw [MeasurableEquiv.symm_apply_apply]
  exact (J).read z

theorem primeSplit_norm (z : Space r × Space m) :
    ‖((F) z).1‖^2 + ‖((F) z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  obtain ⟨u,rfl⟩ := (G).surjective z
  obtain ⟨v₀,rfl⟩ := complement_onto f A u
  rw [primeSplit_apply,highChange_norm]
  exact prime_norm y d w j v v₀

theorem primeSplit_normal (t : ℝ) :
    ((normal r t).prod (normal m t)).map F = (normal b t).prod (normal h t) := by
  have hp := highChange_normal x y d w j v t
  rw [← hp,Measure.map_map (F).measurable (G).measurable]
  have he : ⇑(F) ∘ ⇑(G) = ⇑((J).equiv) := by
    funext z
    change (J).equiv ((G).symm ((G) z)) = _
    rw [MeasurableEquiv.symm_apply_apply]
  rw [he]
  exact (J).normal_map t

end Six.OutputSecond
