import Six.OutputSecondShared

/-! Average the shared-block entropy against the product pilot law.
The resulting correction uses the measured residual power from each
disclosure and the divergence used by FrameResidual.measure. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel Comparison MeasureTheory Real Finset PilotCharge
  FrameClean FrameLabel PhasePrice Frames

private theorem average {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : X → ℝ} {v : Y → ℝ} {D H : X × Y → ℝ}
    (c g t B : ℝ) (hu : Integrable u μ) (hv : Integrable v ν)
    (hd : Integrable D (μ.prod ν))
    (h : ∀ z, H z = c + (u z.1 + g * v z.2 + t)/B - D z) :
    Integrable H (μ.prod ν) ∧
    (∫ z, H z ∂μ.prod ν) = c + ((∫ i, u i ∂μ) + g * (∫ j, v j ∂ν) + t)/B -
      (∫ z, D z ∂μ.prod ν) := by
  have hx := hu.comp_fst ν
  have hy := (hv.comp_snd μ).const_mul g
  have ht := (hx.fun_add hy).fun_add (integrable_const t)
  have hc := integrable_const (μ := μ.prod ν) c
  rw [funext h]
  refine ⟨(hc.fun_add (ht.div_const B)).sub hd, ?_⟩
  rw [integral_sub (hc.fun_add (ht.div_const B)) hd,
    integral_add hc (ht.div_const B), integral_div, integral_add (hx.fun_add hy) (integrable_const _),
    integral_add hx hy, integral_const_mul, integral_fun_fst u, integral_fun_snd v]
  simp

private theorem normalize {N X Y g p B : ℝ} (hb : B = p + g*(1+p)) (hp : 0 ≤ p)
    (hg : 0 < g) :
    N * log B - N + (X + g * Y + N*g)/B =
      N * log B + ((X-N*p) + g*(Y-N*p))/B := by
  rw [hb]
  have h : 0 < p + g*(1+p) := by positivity
  field_simp
  ring

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j j' : Bool}
    (T : Table t x d w j) (U : Table t y d w j') (a : ℝ)

local notation "F" => design d w j x v
local notation "G" => design d w j' y v
local notation "E₁" => FrameCleanRef.shared d w j
local notation "E₂" => FrameCleanRef.shared d w j'
local notation "X" => (fun i => ResidualProject.project d w j (PilotCharge.Design.symbol F i))
local notation "Y" => (fun i => ResidualProject.project d w j' (PilotCharge.Design.symbol G i))
local notation "M" => Fintype.card (AngleTerminal.indices d w)
local notation "μ" => Measure.prod (law x k F) (law y k G)
local notation "HH" => sharedReading x y k F G T.s U.s E₁ E₂
    (ResidualProject.order d w j) (ResidualProject.order d w j') a v.g

def shared := ∫ z, (HH) z ∂μ

def excess := T.disclosure.residualPower (AngleTerminal.shared d w j) - nE d w * (v.g*v.r)

/-- The measured shared term of the second bound. The two tables can
come from either ordering of the senders. -/
theorem shared_entropy (ha : a^2 = v.g) (hg : 0 < v.g) :
    Integrable (HH) μ ∧ shared T U a =
      (nE d w : ℝ) * log (As v.g v.r) + (excess T + v.g * excess U)/As v.g v.r - T.star U a := by
  have h := average ((M : ℝ) * log (As v.g v.r) - M) v.g ((M : ℝ) * v.g) (As v.g v.r)
    (integrable_partEnergy x k F T.s E₁ T.hw T.hp)
    (integrable_partEnergy y k G U.s E₂ U.hw U.hp)
    (integrable_starReading x y k F G T.s U.s X Y a v.g (As v.g v.r) T.hw T.hp U.hw U.hp hg)
    (H := HH) (sharedReading_eq x y k F G T.s U.s E₁ E₂
      (ResidualProject.order d w j) (ResidualProject.order d w j') a v.g (As v.g v.r) ha)
  refine ⟨h.1, h.2.trans ?_⟩
  refine congrArg (· - T.star U a) ?_
  erw [AngleTerminal.shared_card, excess, excess, T.measured.1, U.measured.1]
  exact normalize rfl t.private_nonnegative hg

end Six.OutputSecond
