import Six.DirectSimIndex

/-! Replace just the opposite high pilot noises. The direct-frame
pilot coordinates and the common low reading are unchanged. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Finset Comparison
  FrameLabel Frames TerminalRows PilotCharge AngleBridge AngleGeometry FrameBridge Real
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (θ : ℝ)
local notation "S" => weak d w j
local notation "I" => active d w (!j)
local notation "l" => Fintype.card S
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "e" => FrameLabel.direct d w j

def replace (z : Space n) (u : Space q) :=
  (LowAxes.split e S).symm (project e (S)ᶜ (√θ • z),unpack d w j u)

theorem replace_law :
    MeasurePreserving (fun z : Space n × Space q => replace d w j θ z.1 z.2)
      ((stdGaussian (Space n)).prod (normal q θ)) (normal n θ) := by
  have hn : MeasurePreserving (fun z : Space n => √θ • z)
      (stdGaussian (Space n)) (normal n θ) := ⟨measurable_id.const_smul (√θ),rfl⟩
  have hp := ((project_normal e (S)ᶜ θ).comp hn).prod (unpack_noise d w j θ)
  exact ((split_normal e S θ).symm (LowAxes.split e S)).comp hp

theorem replace_weak (z : Space n) (u : Space q) :
    project e S (replace d w j θ z u) = unpack d w j u :=
  congrArg Prod.snd ((LowAxes.split e S).apply_symm_apply
    (project e (S)ᶜ (√θ • z),unpack d w j u))

theorem replace_other (z : Space n) (u : Space q) (i : d.Index) (hi : i ∉ S) :
    ⟪(e) i, replace d w j θ z u⟫ = ⟪(e) i,√θ • z⟫ := by
  have he : project e (S)ᶜ (replace d w j θ z u) = project e (S)ᶜ (√θ • z) :=
    congrArg Prod.fst ((LowAxes.split e S).apply_symm_apply
      (project e (S)ᶜ (√θ • z),unpack d w j u))
  let r : ↥((S)ᶜ : Finset d.Index) := ⟨i,mem_compl.mpr hi⟩
  let f := Fintype.equivFin (↥((S)ᶜ : Finset d.Index))
  have hk := congrArg (fun y => y (f r)) he
  change ⟪(e) (f.symm (f r)).val, _⟫ = ⟪(e) (f.symm (f r)).val,_⟫ at hk
  rw [Equiv.symm_apply_apply] at hk
  exact hk

variable (x : Word n) (v : Reference)

theorem replace_pilot (z : Space n) (u : Space q) :
    (design d w j x v).pilot (replace d w j θ z u) =
      (design d w j x v).pilot (√θ • z) := by
  ext i
  let r := (Fintype.equivFin ↥((parts d w j)ᶜ : Finset d.Index)).symm i
  exact replace_other d w j θ z u r.val (fun h => mem_compl.mp r.property (weak_subset d w j h))

theorem replace_low (z : Space n) (u : Space q) :
    lowSignal d w j x v (replace d w j θ z u) = lowSignal d w j x v (√θ • z) := by
  ext i
  let r := (Fintype.equivFin (lowSet x d w j v)).symm i
  suffices hh : ∀ a ∈ lowSet x d w j v,
      ⟪terminalAxes x (design d w j x v) a,replace d w j θ z u⟫ =
      ⟪terminalAxes x (design d w j x v) a,√θ • z⟫ from hh r.val r.property
  rintro (a|a) ha
  · rw [terminalAxes_inl,terminalAxes_inl,replace_pilot]
  · exact False.elim (mem_filter.mp ha).2

end Six.DirectSim
