import Six.RealFlowAlign
import Six.RealFlowGlue
import Six.RealFlowPlan

/-! Disintegrate the coupled residual law over both physical
experiments. Neither experiment has to expose the other's labels. -/
noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory HeatBlocks Letters.Channel Comparison Comparison.TwoRows
  FrameLabel Finset Real
open scoped RealInnerProductSpace ProbabilityTheory

variable {ι J A κ Ω Ω' : Type} [Fintype ι] [Fintype J] [MeasurableSpace A]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {k : Constants} {v : Reference} {b : Heats} {u : ℝ}
    {row : κ → Option Bool} {e : OrthonormalBasis κ ℝ (Space n)}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {X Q : Ω → Space n} {Y Q' : Ω' → Space n} {S T : κ → ℝ}
    {K : Finset κ}

local notation "E" => Space n
local notation "V" => Space (Fintype.card K)
local notation "γ" => stdGaussian (Space n)

variable {a : Classes ι J (Space (Fintype.card K)) A}
    (h : Classes.Placement a k v b u row e μ S X Q)

abbrev CoupledSpace (Ω Ω' : Type) (n m : ℕ) :=
  ((Ω × Space n) × Space m) × (Ω' × Space n)

local notation "Ξ" => CoupledSpace Ω Ω' n (Fintype.card K)

variable {h} [StandardBorelSpace Ω'] (l : Alignment (K := K) h T ρ Y Q')

include l in
set_option maxHeartbeats 1300000 in
theorem aligned_transport (m : Smoothing k b) {δ : ℝ} (hv : Valid v δ)
    (hg : 5*v.g ≤ b.η₀) (hu : u ∈ Set.Icc b.ell 1)
    (hx : MemLp X 2 μ) (hq : MemLp Q 2 μ)
    (hy : Measurable Y) (hy' : MemLp Y 2 ρ) (hr : Measurable Q') (hr' : MemLp Q' 2 ρ)
    (hc : ∀ t, (∑ j ∈ univ.filter (fun j => row j = some t),
      ∫ w, ⟪e j,Q w.1⟫ * h.Z.val j w ∂μ.prod γ) = 0)
    {M : Bool → ℝ} (hm : ∀ t, (∑ j ∈ univ.filter (fun j => row j = some t),
      ∫ w, h.Z.val j w ^ 2 ∂μ.prod γ) = M t) :
    ∃ ν : Measure (Ξ), HasLaw (fun w => w.1.1) (μ.prod γ) ν ∧
      HasLaw Prod.snd (ρ.prod γ) ν ∧
      Nonempty (Transport row e (fun w => w.1.1) Prod.snd ν X Y Q' S T
        (target k v b u) M (a.divergence k v b u)) := by
  let : Nonempty Ω' := nonempty_of_isProbabilityMeasure ρ
  obtain ⟨c,hi,hcost⟩ := a.couple k v b m hv hg hu
  obtain ⟨ν,hp,hq',hl,he⟩ := realize_joint c h.law (l.mg.prodMk l.mq) (l.sample hy hr)
  let D (z : Ξ) := l.I (a.residual k v b u (h.point z.1.1) - z.1.2)
  have ho : ∀ᵐ z ∂ν, output e S X z.1.1 = output e T Y z.2 + D z := by
    filter_upwards [hp.quasiMeasurePreserving.ae l.observed,he] with z hz hz'
    have h₁ : l.g (h.point z.1.1).1.1 =
        (trialInfo e K T Y (activePart row e ∘ Q') z.2).1 :=
      congrArg (fun r => r.1.1) hz'
    have h₂ : z.1.2 = project e K (rootMap e T z.2.2) := congrArg Prod.snd hz'
    rw [hz,h₁,← l.restore]
    unfold D
    rw [map_sub,h₂]
    abel
  have hd : MemLp D 2 ν := by
    refine ((hp.hasLaw.memLp_comp (output_mem e S μ hx)).sub
      (hq'.hasLaw.memLp_comp (output_mem e T ρ hy'))).ae_eq ?_
    filter_upwards [ho] with z hz
    simp only [Pi.sub_apply,Function.comp_apply,hz,add_sub_cancel_left]
  refine ⟨ν,hp.hasLaw,hq'.hasLaw,⟨transport_of_plan row e c hi hcost h.axis h.active hl hd
    (fun j => ae_of_all _ fun _ => l.insert j _) hp.hasLaw hq'.hasLaw hq hr' h.Z ?_ ?_ ho
    (fun j hj => ae_of_all _ fun _ => l.kept j hj _) hc hm⟩⟩
  · intro j t hj
    filter_upwards [he,hp.quasiMeasurePreserving.ae h.known] with z hz hz'
    have h₁ : h.q (h.point z.1.1).1.1 = activePart row e (Q' z.2.1) :=
      congrArg (fun r => r.1.2) hz
    rw [hz',h₁,active_inner row e j t hj]
  · intro j t hj
    have hj' : j ∈ univ.filter (fun r => row r = some t) := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [h.active] at hj'
    obtain ⟨r,_,rfl⟩ := mem_map.mp hj'
    filter_upwards [he] with z hz
    have h₂ : z.1.2 = project e K (rootMap e T z.2.2) := congrArg Prod.snd hz
    change h.Z.val (h.axis r) z.1.1 = √(T (h.axis r)) * ⟪e (h.axis r),z.2.2⟫ +
      ⟪e (h.axis r),D z⟫
    unfold D
    rw [h.Z_val,l.insert,inner_sub_right,h₂,l.projected]
    abel

end Six.EntranceReal.RealFlow
