import Letters.MomentRecovery
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Nat.Choose.Sum

/-! Moment recovery for actual independent scalar inputs and additive noise.
The probability space can vary with the two laws being compared. -/
noncomputable section

namespace Letters.ScalarMoments
open MeasureTheory ProbabilityTheory Finset Filter MomentRecovery Asymptotics

variable {Ω T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {k : ℕ}

def Through (μ : Measure Ω) (X : Ω → ℝ) (k : ℕ) :=
  ∀ j ≤ k, Integrable (fun ω => X ω ^ j) μ

def moment (μ : Measure Ω) (X : Ω → ℝ) (j : ℕ) :=
  ∫ ω, X ω ^ j ∂μ

theorem addition (hx : Through μ X k) (hy : Through μ Y k)
    (hi : IndepFun X Y μ) (a : ℝ) (j : ℕ) (hj : j ≤ k) :
    Integrable (fun ω => (X ω + a*Y ω)^j) μ ∧
    moment μ (fun ω => X ω + a*Y ω) j =
      ∑ i ∈ range (j+1), (j.choose i : ℝ)*a^i * (moment μ Y i * moment μ X (j-i)) := by
  let F := fun i ω => Y ω^i * X ω^(j-i)
  let c := fun i => (j.choose i : ℝ)*a^i
  have hh (i : ℕ) : IndepFun (fun ω => Y ω^i) (fun ω => X ω^(j-i)) μ :=
    hi.symm.comp (measurable_id.pow_const i) (measurable_id.pow_const (j-i))
  have hu (i : ℕ) (_ : i ∈ range (j+1)) :
      Integrable (fun ω => X ω^(j-i)) μ := hx _ ((Nat.sub_le _ _).trans hj)
  have hv (i : ℕ) (h : i ∈ range (j+1)) :
      Integrable (fun ω => Y ω^i) μ := hy _ ((Nat.lt_succ_iff.mp (mem_range.mp h)).trans hj)
  have hterm (i : ℕ) (h : i ∈ range (j+1)) :
      Integrable (fun ω => c i * F i ω) μ :=
    ((hh i).integrable_mul (hv i h) (hu i h)).const_mul _
  have he : (fun ω => (X ω + a*Y ω)^j) =
      fun ω => ∑ i ∈ range (j+1), c i * F i ω := by
    funext ω
    rw [add_comm, add_pow]
    refine sum_congr rfl fun i _ => ?_
    unfold c F
    rw [mul_pow]
    ring
  unfold moment
  rw [he]
  refine ⟨integrable_finsetSum _ hterm,?_⟩
  rw [integral_finsetSum _ hterm]
  refine sum_congr rfl fun i h => ?_
  rw [integral_const_mul]
  exact congrArg (c i * ·) ((hh i).integral_mul_eq_mul_integral
    (hv i h).aestronglyMeasurable (hu i h).aestronglyMeasurable)

/-- A family of experiments. The independent noise can be different
at the two receivers. -/
structure Experiment (T Ω : Type*) [MeasurableSpace Ω] (a b : ℝ) (k : ℕ) where
  law : T → Measure Ω
  prob : ∀ t, IsProbabilityMeasure (law t)
  X : T → Ω → ℝ
  Y : T → Ω → ℝ
  Z₁ : T → Ω → ℝ
  Z₂ : T → Ω → ℝ
  xmom : ∀ t, Through (law t) (X t) k
  ymom : ∀ t, Through (law t) (Y t) k
  zmom₁ : ∀ t, Through (law t) (Z₁ t) k
  zmom₂ : ∀ t, Through (law t) (Z₂ t) k
  inputs : ∀ t, IndepFun (X t) (Y t) (law t)
  noise₁ : ∀ t, IndepFun (fun ω => X t ω + a*Y t ω) (Z₁ t) (law t)
  noise₂ : ∀ t, IndepFun (fun ω => Y t ω + b*X t ω) (Z₂ t) (law t)

namespace Experiment

variable {a b : ℝ} (p : Experiment T Ω a b k)

def profile (A : T → Ω → ℝ) : Profile T := fun j t => moment (p.law t) (A t) j

def out₁ := p.profile (fun t ω => p.X t ω + a*p.Y t ω + p.Z₁ t ω)
def out₂ := p.profile (fun t ω => p.Y t ω + b*p.X t ω + p.Z₂ t ω)

theorem unit (A : T → Ω → ℝ) : UnitMass (p.profile A) := by
  intro t
  let : IsProbabilityMeasure (p.law t) := p.prob t
  simp [profile,moment]

theorem formula (A B Z : T → Ω → ℝ) (c : ℝ)
    (ha : ∀ t, Through (p.law t) (A t) k) (hb : ∀ t, Through (p.law t) (B t) k)
    (hz : ∀ t, Through (p.law t) (Z t) k)
    (hi : ∀ t, IndepFun (A t) (B t) (p.law t))
    (hiz : ∀ t, IndepFun (fun ω => A t ω + c*B t ω) (Z t) (p.law t))
    {j : ℕ} (hj : j ≤ k) (t : T) :
    p.profile (fun t ω => A t ω + c*B t ω + Z t ω) j t =
      mix 1 (mix c (p.profile A) (p.profile B)) (p.profile Z) j t := by
  have hm : Through (p.law t) (fun ω => A t ω + c*B t ω) k :=
    fun m h => (addition (ha t) (hb t) (hi t) c m h).1
  have hh := (addition hm (hz t) (hiz t) 1 j hj).2
  simp only [one_mul] at hh
  refine hh.trans (sum_congr rfl fun i _ => ?_)
  rw [(addition (ha t) (hb t) (hi t) c (j-i) ((Nat.sub_le _ _).trans hj)).2]
  rfl

theorem first_eq {j : ℕ} (hj : j ≤ k) (t : T) :
    p.out₁ j t = mix 1 (mix a (p.profile p.X) (p.profile p.Y)) (p.profile p.Z₁) j t :=
  p.formula _ _ _ a p.xmom p.ymom p.zmom₁ p.inputs p.noise₁ hj t

theorem second_eq {j : ℕ} (hj : j ≤ k) (t : T) :
    p.out₂ j t = mix 1 (mix b (p.profile p.Y) (p.profile p.X)) (p.profile p.Z₂) j t :=
  p.formula _ _ _ b p.ymom p.xmom p.zmom₂ (fun t => (p.inputs t).symm) p.noise₂ hj t

variable {Ω' : Type*} [MeasurableSpace Ω'] (q : Experiment T Ω' a b k)

/-- Uniform comparison through a fixed degree. The two noises and the
reference noises need the same moment profiles, without a coupling. -/
theorem recover_inputs {l : Filter T} {ε : T → ℝ}
    (he : ε =O[l] fun _ => (1 : ℝ)) (hab : |a*b| < 1)
    (bx : Bounded l (q.profile q.X) k) (by' : Bounded l (q.profile q.Y) k)
    (bz : Bounded l (p.profile p.Z₁) k)
    (hp : p.profile p.Z₂ = p.profile p.Z₁)
    (hq₁ : q.profile q.Z₁ = p.profile p.Z₁) (hq₂ : q.profile q.Z₂ = p.profile p.Z₁)
    (h₁ : Close l ε p.out₁ q.out₁ k) (h₂ : Close l ε p.out₂ q.out₂ k) :
    Close l ε (p.profile p.X) (q.profile q.X) k ∧
    Close l ε (p.profile p.Y) (q.profile q.Y) k := by
  refine recover he hab (p.unit _) (p.unit _) (q.unit _) (q.unit _)
    (p.unit _) bx by' bz ?_ ?_
  · intro j hj
    refine (h₁ j hj).congr_left fun t => ?_
    rw [p.first_eq hj,q.first_eq hj,hq₁]
  · intro j hj
    refine (h₂ j hj).congr_left fun t => ?_
    rw [p.second_eq hj,q.second_eq hj,hp,hq₂]

end Experiment
end Letters.ScalarMoments
