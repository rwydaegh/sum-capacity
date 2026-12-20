import Six.HighWitness

/-! # The posterior and physical labels agree on their first coordinate -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry Real
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment

local notation "A" => Fin (Fintype.card (Fin (PilotCharge.Design.count F)) + 1)

def PilotDraw.Matched {T : Table t x d w j} (D : T.PilotDraw) : Prop :=
  ∃ L : T.disclosure.experiment.Ω → Space (F).dimK × A, Measurable L ∧
    T.disclosure.experiment.labels = MeasurableSpace.comap L inferInstance ∧
    T.disclosure.experiment.law.map (fun ω => (L ω, (F).code (T.disclosure.experiment.msg ω))) =
      (PilotCharge.law x k F ⊗ₘ PilotSeed.weightKernel T.s T.hw) ⊗ₘ PilotSeed.postKernel T.s T.hp ∧
    ∀ ω, (L ω).1 = (√k.θ)⁻¹ • (F).pilot (T.pilotWord D.ξ ω)

theorem matched_draw : ∃ D : T.PilotDraw, D.Matched := by
  obtain ⟨K,N,ξ,R,D,hk,hn,hD,hl,hz,hN,hK,hdraw,hjoint⟩ := T.aligned
  refine ⟨⟨ξ,R,hz,hN,?_,?_⟩,fun ω => (K ω,N ω),hk.prodMk hn,hl,hjoint,?_⟩
  · have hp : Measurable[(e).labels] K := by
      rw [hl]
      exact measurable_fst.comp (comap_measurable (fun ω => (K ω,N ω)))
    have he : (F).pilot ∘ T.pilotWord ξ = fun ω => √k.θ • K ω := by
      funext ω
      rw [Function.comp_apply,pilotWord,map_add,map_smul,hK,smul_add,smul_inv_smul₀
        (sqrt_pos.mpr t.θ_pos).ne']
    unfold knownPilot
    rw [he]
    exact hp.const_smul (√k.θ)
  · have hh := T.direct_known
    rw [hl] at hh
    obtain ⟨f,hf,hef⟩ := hh.exists_eq_measurable_comp
    let J (u : x.I × Space (F).dimK × unitInterval) :=
      (√k.θ)⁻¹ • (F).pilot (x.X u.1) + (√k.θ)⁻¹ • u.2.1
    have hj : Measurable J :=
      (((measurable_of_finite (fun i => (F).pilot (x.X i))).comp measurable_fst).const_smul
        (√k.θ)⁻¹).add (measurable_snd.fst.const_smul (√k.θ)⁻¹)
    have hJ (ω : (e).Ω) : J ((e).msg ω,(F).pilot (√k.θ • ξ ω),R ω) = K ω := by
      simp only [J,map_smul,inv_smul_smul₀ (sqrt_pos.mpr t.θ_pos).ne',hK]
    refine ⟨fun u => f (J u,D (u.1,J u,u.2.2)),
      hf.comp (hj.prodMk (hD.comp (measurable_fst.prodMk (hj.prodMk measurable_snd.snd)))),?_⟩
    intro ω
    simp only [hef,Function.comp_apply,hJ,hdraw]
  · intro ω
    change K ω = (√k.θ)⁻¹ • (F).pilot (T.pilotWord ξ ω)
    rw [pilotWord,map_add,map_smul,smul_add,inv_smul_smul₀ (sqrt_pos.mpr t.θ_pos).ne',hK]

end Six.FrameClean.Table
