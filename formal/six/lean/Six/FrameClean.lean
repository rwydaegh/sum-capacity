import Six.FrameCleanData
import Six.FrameConditional
import Six.FramePilotRef

/-!
# Reduction using the actual finite pilot selectors

Fix the two heat scales and choose optimal posterior tables. In each
experiment, one disclosure realizes the selected pilot and label.
This fixes the clean identity, both residual moments, and the terminal
divergence before the other estimates are applied.
-/

noncomputable section
namespace Six.FrameClean

open Letters.Channel Frames FrameCov FrameBridge Comparison Comparison.TwoRows
open scoped Topology

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n}

namespace Table

variable {x : Word n} {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

open MeasureTheory ProbabilityTheory Real FrameLabel
open scoped RealInnerProductSpace

local notation "F" => design d w j x v
local notation "A" => Fin (Fintype.card (Fin (PilotCharge.Design.count F)) + 1)

/-- The ambient noise is independent of the letter and auxiliary seed.
Its projections generate both the own-frame high pilot and the
direct-frame pilot observed with the randomized label. -/
def Physical (k : Constants) (l : Disclosure x d w j) : Prop :=
  ∃ (K : l.experiment.Ω → Space (F).dimK) (N : l.experiment.Ω → A)
      (Z : l.experiment.Ω → Space n) (R : l.experiment.Ω → unitInterval)
      (D : x.I × Space (F).dimK × unitInterval → A),
    Measurable K ∧ Measurable N ∧ Measurable D ∧
    l.experiment.labels = MeasurableSpace.comap (fun ω => (K ω,N ω)) inferInstance ∧
    MeasurePreserving (fun ω => (l.experiment.msg ω, Z ω, R ω)) l.experiment.law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)) ∧
    (∀ ω i, ⟪highAxis d w j i, Z ω⟫ = l.experiment.noise ω i) ∧
    (∀ ω, K ω = (√k.θ)⁻¹ • (F).pilot (x.X (l.experiment.msg ω)) + (F).pilot (Z ω)) ∧
    ∀ ω, N ω = D (l.experiment.msg ω, K ω, R ω)

/-- The selected label and the physical noise use the same pilot coordinate. -/
def Aligned (l : Disclosure x d w j) : Prop :=
  ∃ (K : l.experiment.Ω → Space (F).dimK) (N : l.experiment.Ω → A)
      (Z : l.experiment.Ω → Space n) (R : l.experiment.Ω → unitInterval)
      (D : x.I × Space (F).dimK × unitInterval → A),
    Measurable K ∧ Measurable N ∧ Measurable D ∧
    l.experiment.labels = MeasurableSpace.comap (fun ω => (K ω,N ω)) inferInstance ∧
    MeasurePreserving (fun ω => (l.experiment.msg ω, Z ω, R ω)) l.experiment.law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)) ∧
    (∀ ω i, ⟪highAxis d w j i, Z ω⟫ = l.experiment.noise ω i) ∧
    (∀ ω, K ω = (√k.θ)⁻¹ • (F).pilot (x.X (l.experiment.msg ω)) + (F).pilot (Z ω)) ∧
    (∀ ω, N ω = D (l.experiment.msg ω, K ω, R ω)) ∧
    l.experiment.law.map (fun ω => ((K ω,N ω), (F).code (l.experiment.msg ω))) =
      (PilotCharge.law x k F ⊗ₘ PilotSeed.weightKernel T.s T.hw) ⊗ₘ PilotSeed.postKernel T.s T.hp

theorem exists_aligned :
    ∃ l : Disclosure x d w j, FrameConditional.Coupled x d w j k v T.s T.hw T.hp l ∧
      Physical (v := v) k l ∧ T.Aligned l := by
  obtain ⟨D, hD, hseed⟩ := PilotSeed.exists_draw T.s T.hw T.hp
  obtain ⟨l,K,N,hK,hN,h,hL,Z,R,hZ,hhigh,hpilot,hdraw⟩ :=
    FrameCoupling.disclosure_coupled x d w j k v volume D hD
  let f (z : x.I × Space (F).dimK × A) := (z.2, (F).code z.1)
  have hf : Measurable f :=
    measurable_snd.prodMk ((measurable_of_finite (F).code).comp measurable_fst)
  have h' := congrArg (Measure.map f) h
  have hp := measurable_of_finite (fun i => (F).pilot (x.X i))
  have hm := l.experiment.msg_meas
  rw [Measure.map_map hf (hm.prodMk (hK.prodMk hN)),
    Measure.map_map hf (by fun_prop)] at h'
  have hj := h'.trans hseed
  exact ⟨l, ⟨(fun ω => (K ω,N ω)),hK.prodMk hN,hL,hj⟩,
    ⟨K,N,Z,R,D,hK,hN,hD,hL,hZ,hhigh,hpilot,hdraw⟩,
    K,N,Z,R,D,hK,hN,hD,hL,hZ,hhigh,hpilot,hdraw,hj⟩

theorem exists_physical :
    ∃ l : Disclosure x d w j, FrameConditional.Coupled x d w j k v T.s T.hw T.hp l ∧
      Physical (v := v) k l := by
  obtain ⟨l,hc,hp,_⟩ := T.exists_aligned
  exact ⟨l,hc,hp⟩

def disclosure : Disclosure x d w j := T.exists_aligned.choose

theorem coupled :
    FrameConditional.Coupled x d w j k v T.s T.hw T.hp T.disclosure :=
  T.exists_aligned.choose_spec.1

theorem physical : Physical (v := v) k T.disclosure :=
  T.exists_aligned.choose_spec.2.1

theorem aligned : T.Aligned T.disclosure :=
  T.exists_aligned.choose_spec.2.2

theorem measured : T.powers T.disclosure :=
  FrameConditional.residualPower x d w j k v T.s T.hw T.hp T.disclosure T.coupled

end Table

section Rows

variable (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i j : Row)

local notation "f" => common x y k v d

def filled₁ :=
  let r := measured₁ x y k v d a₁ (input₁ x y k v d a₁ i hv T.disclosure)
  T.fill (pilotRef v f r) i

def filled₂ :=
  let s := measured₂ x y k v d a₂ (input₂ x y k v d a₂ j hv U.disclosure)
  U.fill (pilotRef v f s) j

def firstRow := measured₁ x y k v d a₁
  (input₁ x y k v d a₁ (filled₁ x y k v d hv a₁ T i) hv T.disclosure)

def secondRow := measured₂ x y k v d a₂
  (input₂ x y k v d a₂ (filled₂ x y k v d hv a₂ U j) hv U.disclosure)

local notation "r₁" => firstRow x y k v d hv a₁ T i
local notation "r₂" => secondRow x y k v d hv a₂ U j

theorem Dplus₁_nonneg : 0 ≤ (r₁).Dplus :=
  FramePilotRef.Dplus₁ x y k v d a₁ (input₁ x y k v d a₁ i hv T.disclosure) hv

theorem Dplus₂_nonneg : 0 ≤ (r₂).Dplus :=
  FramePilotRef.Dplus₂ x y k v d a₂ (input₂ x y k v d a₂ j hv U.disclosure) hv

theorem facts₁ (h : T.Pending f r₁ r₂) :
    FrameLabel.Facts d (width k v.g) false x v k f r₁ r₂ :=
  T.facts T.disclosure T.measured f r₁ r₂ rfl rfl rfl rfl rfl rfl rfl rfl rfl h

theorem facts₂ (h : U.Pending f r₂ r₁) :
    FrameLabel.Facts d (width k v.g) true y v k f r₂ r₁ :=
  U.facts U.disclosure U.measured f r₂ r₁ rfl rfl rfl rfl rfl rfl rfl rfl rfl h

variable (b : Heats) (m : Smoothing k b)

/-- Estimates still to be supplied for the measured rows. -/
structure Pending : Prop where
  transport₁ : Transport k v f r₁ r₂
  transport₂ : Transport k v f r₂ r₁
  other₁ : T.Pending f r₁ r₂
  other₂ : U.Pending f r₂ r₁
  path₁ : ∃ obs, SyncFacts k v f r₁ r₂ b obs ∧ Nonempty (PathWitness k v f r₁ r₂ b m obs)
  path₂ : ∃ obs, SyncFacts k v f r₂ r₁ b obs ∧ Nonempty (PathWitness k v f r₂ r₁ b m obs)

theorem estimates (h : Pending x y k v d hv a₁ a₂ T U i j b m) :
    FrameBridge.Estimates x y k v d b m f r₁ r₂ :=
  ⟨h.transport₁, h.transport₂,
    facts₁ x y k v d hv a₁ a₂ T U i j h.other₁,
    facts₂ x y k v d hv a₁ a₂ T U i j h.other₂,
    h.path₁, h.path₂⟩

end Rows

section SmallGain

variable (k : Constants) (b : Heats) (m : Smoothing k b)

/-- Local analytic estimates on the actual observations. The choice of
heat scales precedes the finite label optimization. The pilots, label
alphabets and residual powers require no extra existence assumption. -/
def Hypotheses (δ g : ℝ) : Prop :=
  ∀ (v : Reference), v.g = g → ∀ hv : Valid v δ, v.β ≤ v.α → v.α ≤ 10 →
    ∀ a₁ a₂ : ℝ, a₁^2 = v.g → a₂^2 = v.g →
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped v.g 8 x y →
    ∀ d : Planes.Decomposition (low x v.g) (low y v.g),
      let w := width k v.g
      w ≤ 1 / 32 →
      FrameCov.Bounds x v.g (newLow d w) → FrameCov.Bounds y v.g (low y v.g) →
      (∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
          (e : OrthonormalBasis ι ℝ (Space n)) (f : OrthonormalBasis ι' ℝ (Space n)),
        crossSq x v.g (newLow d w) e + crossSq y v.g (low y v.g) f ≤
          8^2 * w * (u d w : ℝ)) →
      ∃ t : Scales k v, ∀ (T : Table t x d w false) (U : Table t y d w true),
        ∃ i j : Row, Pending x y k v d hv a₁ a₂ T U i j b m

theorem hypotheses {δ g : ℝ} (h : Hypotheses k b m δ g) :
    FrameBridge.Hypotheses k b m δ g := by
  intro v hv₀ hv hβα hα a₁ a₂ ha₁ ha₂ n hn x y hc d w hw hx hy hxy
  obtain ⟨t, ht⟩ := h v hv₀ hv hβα hα a₁ a₂ ha₁ ha₂ n hn x y hc d hw hx hy hxy
  obtain ⟨T⟩ := table_exists t x d w false
  obtain ⟨U⟩ := table_exists t y d w true
  obtain ⟨i, j, he⟩ := ht T U
  exact ⟨T.disclosure, U.disclosure, filled₁ x y k v d hv a₁ T i, filled₂ x y k v d hv a₂ U j,
    estimates x y k v d hv a₁ a₂ T U i j b m he⟩

end SmallGain

end Six.FrameClean
