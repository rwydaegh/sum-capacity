import Six.EntranceRealDisclosure
import Six.EntranceRealDrawLaw

/-! A refinement retains the old label and the original posterior mean.
The two laws for each heat permit direct use of data processing for
independently sampled senders. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Entropy
  Letters.Channel Comparison Comparison.TwoRows HighExtras
open scoped ENNReal ProbabilityTheory

variable {ι κ Ω A : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace A] {n : ℕ} (a : Classes ι κ (Space n) Ω)

structure Refinement (A : Type) [MeasurableSpace A] where
  ν : Measure A
  prob : IsProbabilityMeasure ν
  R : A → Ω
  old : MeasurePreserving R ν a.μ
  p : A → Law ι
  hp : Measurable (fun z => (p z).prob)

attribute [instance] Refinement.prob

namespace Refinement

variable {a} (r : Refinement a A) (Q T : κ → ℝ)

def full := a.refine r.p r.old r.hp

theorem coarse (ha : a.p = a.q) (k : Constants) (v : Reference) (b : Heats) (u : ℝ) :
    r.full.coarse k v b u = a.charge (a.Q v) (a.S k v b u) :=
  a.coarse_refine r.old r.p r.hp _ _ ha

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {k : Constants} {f : Frame} {j : Row}

/-- The two pilot signals may use the same underlying observation as
the residual. The Gaussian innovations are fresh. -/
structure Release (k : Constants) (f : Frame) (j : Row) where
  W : Type
  space : MeasurableSpace W
  μ : Measure W
  prob : IsProbabilityMeasure μ
  L : W → Ω
  V : W → Space n
  ml : Measurable L
  mv : Measurable V
  l : ℕ
  m : ℕ
  X : W → Space l
  Y : W → Space m
  mx : Measurable X
  my : Measurable Y
  ix : Integrable (fun w => ‖X w‖^2) μ
  iy : Integrable (fun w => ‖Y w‖^2) μ
  ex : (∫ w, ‖X w‖^2 ∂μ) ≤ j.eB
  ey : (∫ w, ‖Y w‖^2 ∂μ) ≤ 2*k.θ*f.B + 2*j.eB
  original : a.Represents T μ L V
  extra : r.full.Represents T (HighExtras.pair μ l m k.θ) (tag L X Y) (fun z => V z.1.1)

attribute [instance] Release.space Release.prob

theorem release_bound (hQ : ∀ i, 0 ≤ Q i) (ht : ∀ i, 0 < T i)
    (hθ : 0 < k.θ) (h : Release r T k f j) :
    r.full.charge Q T ≤ a.charge Q T + disclosure k f j :=
  a.disclosed r.old r.p r.hp Q T h.μ hQ ht h.ml h.mv h.mx h.my hθ
    h.ix h.iy h.ex h.ey h.original h.extra

/-- Only the interference can carry information about the additional
readings to the receiver. The measurable map F may use the entire
direct experiment, including its independent Gaussian noise. -/
structure Visible {ι' κ' Ω' : Type} [Fintype ι'] [Fintype κ']
    [MeasurableSpace Ω'] [MeasurableSpace ι'] [MeasurableSingletonClass ι']
    {n' : ℕ} (d : Classes ι' κ' (Space n') Ω') (t : ℝ) where
  W : Type
  J : Type
  V : Type
  U : Type
  C : Type
  wspace : MeasurableSpace W
  jspace : MeasurableSpace J
  vspace : MeasurableSpace V
  uspace : MeasurableSpace U
  cspace : MeasurableSpace C
  standard : StandardBorelSpace C
  inhabited : Nonempty C
  μ : Measure W
  ρ : Measure J
  prob : IsProbabilityMeasure μ
  prob' : IsProbabilityMeasure ρ
  L : W → V
  Z : W → C
  O : W → Space n'
  K : J → U
  F : Space n' × J → Space n
  ml : Measurable L
  mz : Measurable Z
  mo : Measurable O
  mk' : Measurable K
  mf : Measurable F
  partner : d.Represents (fun _ => t) μ (fun w => (L w,Z w)) O
  old : a.Represents T (μ.prod ρ) (fun z => (L z.1,K z.2)) (fun z => F (O z.1,z.2))
  new : r.full.Represents T (μ.prod ρ) (fun z => ((L z.1,K z.2),Z z.1))
      (fun z => F (O z.1,z.2))

attribute [instance] Visible.wspace Visible.jspace Visible.vspace Visible.uspace Visible.cspace
  Visible.standard Visible.inhabited Visible.prob Visible.prob'

theorem visible_bound {ι' κ' Ω' : Type} [Fintype ι'] [Fintype κ']
    [MeasurableSpace Ω'] [MeasurableSpace ι'] [MeasurableSingletonClass ι']
    {n' : ℕ} {d : Classes ι' κ' (Space n') Ω'} (B : κ' → ℝ)
    {t : ℝ} (hQ : ∀ i, 0 ≤ Q i) (ht : ∀ i, 0 < T i)
    (hB : ∀ i, 0 ≤ B i) (hh : 0 < t) (h : Visible r T d t) :
    r.full.charge Q T ≤ a.charge Q T + d.heated B t :=
  a.later r.old r.p r.hp Q T h.μ d B h.ρ hQ ht hB hh h.ml h.mz h.mo
    h.mk' h.mf h.partner h.old h.new

end Refinement
end Six.EntranceReal.Classes
