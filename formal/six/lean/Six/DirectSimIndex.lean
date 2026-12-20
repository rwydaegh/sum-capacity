import Six.DirectSimFrame
import Six.HighInputs

/-! Match the direct high pilot and the own weak reading by their
common active block. This includes isolated lines. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Finset Comparison
  FrameLabel Frames TerminalRows PilotCharge AngleBridge AngleGeometry FrameBridge
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)
local notation "S" => weak d w j
local notation "I" => active d w (!j)
local notation "l" => Fintype.card S
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)

theorem weak_geometry (i : d.Index) (h : i ∈ S) :
    i.1 ∈ I ∧ FrameLabel.direct d w j i = hi i.1.val (!j) ∧
      FrameLabel.direct d w (!j) i = lo i.1.val j := by
  have ht := (mem_filter.mp h).2
  clear h
  obtain ⟨⟨b,hb⟩,k⟩ := i
  cases b with
  | line v hv hp hq =>
    change Fin 1 at k
    fin_cases k
    erw [tag_line d w hb] at ht
    refine ⟨?_,?_⟩
    · simp [active,lineType,paired]
      simpa using ht
    · cases j <;> simp only [Bool.not_true,Bool.not_false,FrameCleanRef.direct_false] <;>
        simp only [FrameLabel.direct,↓reduceIte, first, Frames.second,partner,d.basis_apply]
      all_goals erw [d.basis_apply]; exact ⟨rfl,rfl⟩
  | plane a b r c ha =>
    change Fin 2 at k
    erw [tag_plane d w hb k] at ht
    have hu : ¬ c^2 < w := by
      intro hh
      cases j <;> fin_cases k <;> simp [hh] at ht
    refine ⟨by simp [active,paired,le_of_not_gt hu],?_⟩
    cases j <;> fin_cases k <;> simp [hu] at ht
    all_goals
      simp only [Bool.not_true,Bool.not_false,FrameCleanRef.direct_false]
      simp only [FrameLabel.direct,↓reduceIte,first,Frames.second,partner,d.basis_apply,
        paired,le_of_not_gt hu,decide_true]
      erw [d.basis_apply]
      simp only [marked,hu,decide_false]
      exact ⟨rfl,rfl⟩

def block : ↥(S) ↪ ↥(I) where
  toFun i := ⟨i.val.1,(weak_geometry d w j i.val i.property).1⟩
  inj' i r h := by
    have hh : i.val.1 = r.val.1 := congrArg Subtype.val h
    apply Subtype.ext
    apply (FrameLabel.direct d w j).orthonormal.linearIndependent.injective
    rw [(weak_geometry d w j i.val i.property).2.1,(weak_geometry d w j r.val r.property).2.1,hh]

def slot : Fin l ↪ Fin q :=
  ((Fintype.equivFin S).symm.toEmbedding.trans (block d w j)).trans
    (AngleTerminal.left (↥(I)) (Fin 0))

def unpack (u : Space q) : Space l := AngleBridge.select (slot d w j) u

theorem unpack_noise (t : ℝ) :
    MeasurePreserving (unpack d w j) (normal q t) (normal l t) := by
  have h := AngleBridge.select_normal (slot d w j)
  refine ⟨h.measurable,?_⟩
  erw [normal,normal,Measure.map_map h.measurable (by fun_prop),← h.map_eq,
    Measure.map_map (by fun_prop) h.measurable]
  rfl

theorem unpack_pack (u : V I) (i : Fin l) :
    unpack d w j (AngleTerminal.pack u (0 : Space 0)) i =
      u (block d w j ((Fintype.equivFin S).symm i)) :=
  congrArg (fun z : V I => z (block d w j ((Fintype.equivFin S).symm i)))
    (AngleTerminal.select_pack u (0 : Space 0))

theorem weak_subset : (S) ⊆ parts d w j := by
  intro i hi
  rw [parts,mem_filter]
  refine ⟨mem_univ _,?_⟩
  rw [(mem_filter.mp hi).2]
  cases j <;> rfl

end Six.DirectSim
