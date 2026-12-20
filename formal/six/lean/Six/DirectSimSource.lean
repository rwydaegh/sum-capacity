import Six.HighLabels

/-! The selected posterior mean is a measurable function of the message,
the direct pilot component of the ambient noise, and the independent seed. -/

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

def meanFromPilot (ξ : (e).Ω → Space n) (R : (e).Ω → unitInterval) : Prop :=
  ∃ Y : x.I × Space (F).dimK × unitInterval → Space (F).dimV, Measurable Y ∧
    ∀ ω, T.directMean ω = Y ((e).msg ω,(F).pilot (√k.θ • ξ ω),R ω)

theorem physical_full :
    ∃ (ξ : (e).Ω → Space n) (R : (e).Ω → unitInterval),
      MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
        (x.p.dist.prod ((stdGaussian (Space n)).prod volume)) ∧
      (∀ ω i, inner ℝ (highAxis d w j i) (ξ ω) = (e).noise ω i) ∧
      T.knownPilot ξ ∧ T.meanFromPilot ξ R := by
  obtain ⟨K,N,ξ,R,D,_,_,hD,hl,hz,hN,hK,hdraw⟩ := T.physical
  refine ⟨ξ,R,hz,hN,?_,?_⟩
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

end Six.FrameClean.Table
