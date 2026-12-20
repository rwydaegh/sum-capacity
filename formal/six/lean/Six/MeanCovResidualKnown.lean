import Six.HighJoint

/-! The weak observation minus the rotated error, and the low pilot
itself, are measurable with respect to the original disclosed labels. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim Finset
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n)

local notation "F" => FrameLabel.direct d w j
local notation "D" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "S" => weak d w j
local notation "l" => Fintype.card S
local notation "I" => active d w (!j)
local notation "L" => lowSignal d w j x v

theorem weighted_label (hp : T.knownPilot ξ) (i : ↥S) :
    Measurable[(e).labels] (fun ω => Frames.s i.val.1.val *
      ⟪F (partner d w i.val), T.pilotWord ξ ω⟫) := by
  by_cases hm : paired w i.val.1.val = true
  · have hh := HighAngles.other d w j i.val i.property hm
    have hu := (mem_filter.mp hh).2
    have hn : partner d w i.val ∉ parts d w j := by
      intro h
      have ha := (mem_filter.mp h).2
      rw [hu] at ha
      cases j <;> contradiction
    let a : ↥((parts d w j)ᶜ : Finset d.Index) := ⟨partner d w i.val,mem_compl.mpr hn⟩
    let r := Fintype.equivFin ↥((parts d w j)ᶜ : Finset d.Index)
    have he : Measurable (fun z : Space (D).dimK => z (r a)) := by fun_prop
    have hv := he.comp hp
    change Measurable[(e).labels] (fun ω => ⟪F (r.symm (r a)).val,T.pilotWord ξ ω⟫) at hv
    rw [Equiv.symm_apply_apply] at hv
    exact hv.const_mul _
  · simp only [(HighAngles.single d w j i.val i.property hm).1,zero_mul]
    exact measurable_const

theorem weak_label (hp : T.knownPilot ξ) (i : Fin l) :
    Measurable[(e).labels] (fun ω => weakSignal d w j (x.X ((e).msg ω)) i -
      T.rotated ξ ω (slot d w j i)) := by
  let a := (Fintype.equivFin S).symm i
  have he : Measurable (fun u : V I => u (block d w j a)) := by fun_prop
  have hm := ((he.comp T.mean_known).const_mul (Frames.c a.val.1.val)).sub
    (T.weighted_label ξ hp a)
  convert hm using 1
  funext ω
  rw [T.weak_formula ξ i ω]
  change _ = Frames.c a.val.1.val * T.oppositeMean ω (block d w j a) -
    Frames.s a.val.1.val * ⟪F (partner d w a.val), T.pilotWord ξ ω⟫
  dsimp only [a]
  ring

theorem low_label (hp : T.knownPilot ξ) :
    Measurable[(e).labels] (fun ω => L (T.pilotWord ξ ω)) := by
  let J := TerminalRows.lowSet x d w j v
  let hJ := TerminalRows.selected x d w j v
  have he (ω : (e).Ω) : L (T.pilotWord ξ ω) =
      (HotAxes.pilotSplit x D J hJ ((D).pilot (T.pilotWord ξ ω))).2 :=
    HotAxes.low_signal x D J hJ _
  simp_rw [he]
  exact ((HotAxes.pilotSplit x D J hJ).measurable.comp hp).snd

theorem message_lp : MemLp (x.X ∘ (e).msg) 2 (e).law := by
  rw [memLp_two_iff_integrable_sq_norm
    ((measurable_of_finite x.X).comp (e).msg_meas).aestronglyMeasurable]
  exact (Integrable.of_finite (f := fun i => ‖x.X i‖^2)).comp_measurable (e).msg_meas

theorem low_lp (hz : MeasurePreserving ξ (e).law (stdGaussian (Space n))) :
    MemLp (fun ω => L (T.pilotWord ξ ω)) 2 (e).law := by
  have hn : MemLp ξ 2 (e).law := IsGaussian.memLp_two_id.comp_measurePreserving hz
  have hp := T.message_lp.add (hn.const_smul (Real.sqrt k.θ))
  exact hp.continuousLinearMap_comp (L).toContinuousLinearMap

end Six.FrameClean.Table
