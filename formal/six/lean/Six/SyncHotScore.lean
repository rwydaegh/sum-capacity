import Six.SyncProjectBase
import Six.LowConditional
import Six.HeatBlocksContraction

/-! Conditional logarithmic Sobolev inequality in the original coordinates.
The displayed score is evaluated in standardized coordinates. -/

noncomputable section
namespace Six.SyncHot
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Entropy HeatBlocks Real SyncJoin SyncProject FineDiagonal Finset
open scoped ENNReal RealInnerProductSpace

theorem scalar_score {P K β : ℝ} (hp : 0 < P) (hk : 0 < K) (hb : 0 ≤ β) (t y : ℝ) :
    (1+K/P)*√K*t - K/P*(y-β*t)/√K =
      (√K * (P+(K+β))/P) * (t - y/(P+(K+β))) := by
  have ha := sqrt_pos.mpr hk
  have ht := add_pos hp (add_pos_of_pos_of_nonneg hk hb)
  field_simp
  rw [sq_sqrt hk.le]
  ring

theorem scalar_cost {P K β g l J : ℝ} (hp : 0 < P) (hk : 0 < K) (hb : 0 ≤ β)
    (hg : 0 ≤ g) (hj : 0 ≤ J) (hr : l*K = g) :
    g/P * ((P+(K+β))*J) ≤ l * ((√K * (P+(K+β))/P)^2 * J) := by
  rw [div_pow,mul_pow,sq_sqrt hk.le]
  have he : l * (K * (P+(K+β))^2 / P^2 * J) =
      g/P * ((P+(K+β))*J) * ((P+(K+β))/P) := by
    rw [← hr]
    ring
  rw [he]
  exact le_mul_of_one_le_right (by positivity)
    ((one_le_div hp).mpr (le_add_of_nonneg_right (by positivity)))

variable {n : ℕ} {ι : Type} (U : ι → Space n) (K : Fin n → ℝ) (β : ℝ)

def raw := rootMap (axes n) K ∘ U

def temps (i : Fin n) := K i + β

variable (hk : ∀ i, 0 < K i) (hb : 0 ≤ β)
include hk hb

theorem centers_eq :
    centers (axes n) (raw U K) (temps K β) = SyncProject.star U K β := by
  funext j
  ext i
  have hv : SyncProject.T K β i = (K i+β)/K i := by
    rw [SyncProject.T,add_div,div_self (hk i).ne']
  have he := FineRotation.diag_inner (axes n) (fun l => (√(temps K β l))⁻¹) i (raw U K j)
  simp only [axes,EuclideanSpace.basisFun_inner] at he
  rw [centers,he,SyncProject.star_apply,raw,Function.comp_apply,root_apply,temps,a,hv,
    sqrt_div (add_pos_of_pos_of_nonneg (hk i) hb).le,inv_div]
  ring

theorem actual_eq (j : ι) (z : Space n) (i : Fin n) :
    SyncProject.actual K β i (SyncProject.star U K β j + z) =
      (raw U K j + rootMap (axes n) (temps K β) z) i := by
  have hv : SyncProject.T K β i = (K i+β)/K i := by
    rw [SyncProject.T,add_div,div_self (hk i).ne']
  have ht := sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hk i) hb)
  rw [SyncProject.actual, PiLp.add_apply, PiLp.add_apply, SyncProject.star_apply, a, hv,
    sqrt_div (add_pos_of_pos_of_nonneg (hk i) hb).le,inv_div,root_apply,temps,raw,
    Function.comp_apply,root_apply,mul_add,← mul_assoc,mul_div_cancel₀ _ ht.ne']

variable [Fintype ι] (p : Law ι) (P : ℝ)

def test (i : Fin n) (h : ℝ) (y : Space n) :=
  (1+h) * √(K i) * SyncProject.score p U K β i y -
    h * (SyncProject.actual K β i y - β * SyncProject.score p U K β i y) / √(K i)

local notation "R" => FineDiagonal.relative (axes n) p (raw U K) (fun _ => P) (temps K β)
local notation "F" => FineDiagonal.J (axes n) p (raw U K) (fun _ => P) (temps K β)
local notation "γ" => stdGaussian (Space n)

theorem test_eq (hp : 0 < P) (i : Fin n) (j : ι) (z : Space n) :
    test U K β p i (K i/P) (SyncProject.star U K β j + z) =
      (√(K i)*(P+(K i+β))/P) * R i j z := by
  rw [test,scalar_score hp (hk i) hb,FineDiagonal.relative,centers_eq U K β hk hb,
    actual_eq U K β hk hb]
  simp only [SyncProject.score,temps,axes,EuclideanSpace.basisFun_inner,
    div_eq_mul_inv,rootMap]
  ring

theorem test_cost (hp : 0 < P) (i : Fin n) :
    (∑ j, p.prob j * ∫ z, test U K β p i (K i/P) (SyncProject.star U K β j + z) ^ 2 ∂γ) =
      (√(K i)*(P+(K i+β))/P)^2 * F i := by
  simp_rw [test_eq U K β hk hb p P hp, mul_pow, integral_const_mul]
  rw [FineDiagonal.J,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem lsi (S : Finset (Fin n)) (h l : Fin n → ℝ) {k g : ℝ}
    (hp : 0 < P) (hg : 0 ≤ g) (hs : ∀ i ∈ S, K i = k)
    (hh : ∀ i ∈ S, h i = K i/P) (hr : ∀ i ∈ S, l i * K i = g) :
    g/P * (2 * (CostLow.divergence
        (LowConditional.joint (axes n) p (raw U K) S (temps K β)) (P+(k+β))).toReal) ≤
      ∑ i ∈ S, l i * ∑ j, p.prob j *
        ∫ z, test U K β p i (h i) (SyncProject.star U K β j + z)^2 ∂γ := by
  have ht (i) : 0 < temps K β i := add_pos_of_pos_of_nonneg (hk i) hb
  have hq (i) : 0 < P + temps K β i := add_pos hp (ht i)
  have he := LowConditional.normal (axes n) p (raw U K) (fun _ => P) S (temps K β)
    ht hq (b := P+(k+β)) (fun i hi => by rw [temps,hs i hi])
  rw [LowDisintegrate.conditionalKL_eq] at he
  rw [CostLow.divergence,he]
  refine (mul_le_mul_of_nonneg_left (TerminalScore.weighted (axes n) p (raw U K)
    (fun _ => P) S (temps K β) ht hq).2 (div_nonneg hg hp.le)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [hh i hi,test_cost U K β hk hb p P hp]
  exact scalar_cost hp (hk i) hb hg (HeatBlocks.J_nonneg _ _ _ _ _ i) (hr i hi)

end Six.SyncHot
