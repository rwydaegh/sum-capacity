import Six.SyncJoinRegression
import Six.SyncProjectBase
import Six.SyncLabel

/-! A coordinate of the displacement is the corresponding standardized
second center times the square root of its two variance factors. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

open SyncJoin Sync MMSE ShiftLaw

variable (s : Setup n m) (lam : ℝ) (X Z : Word (n+m)) (β w : ℝ)

local notation "P" => mix X.p Z.p
local notation "γ" => stdGaussian (Space (n+m))
local notation "U" => Sync.reading (s.run lam) X Z w
local notation "V" => (Sync.opposite (s.run lam) Z w ∘ (Prod.snd : X.I × Z.I → Z.I))
local notation "K" => s.directHeat lam w
local notation "O" => s.oppositeHeat lam w
local notation "Y" => SyncProject.star U K β
local notation "B" => SyncLabel.displacement s.L Z

section
variable (p : Law ι) (y : ι → Space n) (f g : ι → ℝ)

def single := ∫ z, pdf p y z * (MMSE.estimate p y f z)^2

theorem single_nn : 0 ≤ single p y f :=
  integral_nonneg fun _ => mul_nonneg (pdf_pos _ _ _).le (sq_nonneg _)

theorem scalar_expectation (c t : ℝ) (h : ∀ i, g i = c*f i) :
    (∑ j, p.prob j * ∫ z, (t * MMSE.estimate p y g (y j+z))^2 ∂stdGaussian (Space n)) =
      (t*c)^2 * single p y f := by
  have he (z : Space n) : t*MMSE.estimate p y g z = t*c*MMSE.estimate p y f z := by
    simp only [MMSE.estimate,h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hx : (∑ j, p.prob j * ∫ z, (MMSE.estimate p y f (y j+z))^2 ∂stdGaussian (Space n)) =
      single p y f := by
    refine (atom_expectation p y (fun _ z => (MMSE.estimate p y f z)^2)
      (fun j => (estimate_lp p y f j).integrable_sq)).trans ?_
    apply integral_congr_ae
    filter_upwards with z
    exact (sum_mul ..).symm
  rw [← hx]
  simp only [he,mul_pow,integral_const_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end

def rowCost (i : Fin (n+m)) := single P Y (fun ij => (B) ij.2 i)

theorem row_nonneg (i : Fin (n+m)) : 0 ≤ rowCost s lam X Z β w i :=
  single_nn _ _ _

theorem row_scale (i : Fin n) (ho : 0 < (O) (Fin.castAdd m i)) (t : ℝ) :
    let j := Fin.castAdd m i
    (∑ a, (P).prob a * ∫ z,
      (t * SyncProject.posterior P U V K β j ((Y) a+z))^2 ∂γ) =
      t^2/(s.a i * (O) j) * rowCost s lam X Z β w j := by
  intro j
  let c := (√((O) j))⁻¹ * (√(s.a i))⁻¹
  have hs : 0 < s.a i := s.a_pos _
  have hx (a : X.I × Z.I) : (V) a j = c * (B) a.2 j := by
    change invStd ((O) j) * Z.X a.2 j = c * (SyncLabel.scale (s.L j) * Z.X a.2 j)
    have h₀ : SyncLabel.scale (s.L j) = √(s.a i) := by
      unfold j
      rw [Setup.L,cat_left]
      rfl
    rw [h₀,invStd_eq ho]
    unfold c
    rw [mul_assoc,inv_mul_cancel_left₀ (sqrt_pos.mpr hs).ne']
  have ht : (t*c)^2 = t^2/(s.a i * (O) j) := by
    rw [mul_pow]
    unfold c
    rw [mul_pow,inv_pow,inv_pow,sq_sqrt ho.le,sq_sqrt hs.le,← mul_inv,mul_comm ((O) j),
      div_eq_mul_inv]
  refine (scalar_expectation P Y (fun a => (B) a.2 j) (fun a => (V) a j) c t hx).trans ?_
  exact congrArg (· * rowCost s lam X Z β w j) ht

end Six.SyncProbe
