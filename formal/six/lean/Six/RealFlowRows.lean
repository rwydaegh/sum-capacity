import Six.RealFlow
import Six.EntranceRealEntropy

/-! The two active rows can be part of a larger observation. A coordinate
marked none keeps its amplitude and its variance throughout the path.
Such a coordinate affects the score but has no direct velocity term. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Comparison Comparison.TwoRows FineRotation
open scoped RealInnerProductSpace

variable {κ : Type} (row : κ → Option Bool)

def extend (kept : κ → ℝ) (active : Bool → ℝ) (j : κ) :=
  match row j with
  | none => kept j
  | some l => active l

theorem extend_pos {kept : κ → ℝ} {active : Bool → ℝ}
    (hk : ∀ j, row j = none → 0 < kept j) (ha : ∀ l, 0 < active l) (j : κ) :
    0 < extend row kept active j := by
  cases h : row j with
  | none => simpa only [extend,h] using hk j h
  | some l => simpa only [extend,h] using ha l

theorem extend_derivative (kept : κ → ℝ) {a : ℝ → Bool → ℝ} {d : Bool → ℝ} {u : ℝ}
    (hd : ∀ l, HasDerivAt (fun t => a t l) (d l) u) (j : κ) :
    HasDerivAt (fun t => extend row kept (a t) j) (extend row 0 d j) u := by
  cases h : row j with
  | none => simpa only [extend,h,Pi.zero_apply] using hasDerivAt_const u (kept j)
  | some l => simpa only [extend,h] using hd l

variable [Fintype κ]

theorem sum_rows (a d : Bool → ℝ) (F G : κ → ℝ) :
    (∑ j, (extend row 0 d j * F j + 2 * extend row 0 a j * G j)) =
      ∑ l, (d l * (∑ j ∈ univ.filter (fun j => row j = some l), F j) +
        2 * a l * (∑ j ∈ univ.filter (fun j => row j = some l), G j)) := by
  rw [← sum_fiberwise univ row,Fintype.sum_option]
  have h : (∑ j ∈ univ.filter (fun j => row j = none),
      (extend row 0 d j * F j + 2 * extend row 0 a j * G j)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp [extend,(mem_filter.mp hj).2]
  rw [h,zero_add]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j hj => by simp only [extend,(mem_filter.mp hj).2]

variable {E Ω L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (e : OrthonormalBasis κ ℝ E)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Q : Ω → E}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (k : Constants) (v : Reference) (b : Heats)
    (β₀ S₀ : κ → ℝ) {u : ℝ}

local notation "γ" => stdGaussian E

def signal (X Q : Ω → E) (t : ℝ) (w : Ω) :=
  X w + diag e (extend row β₀ (amp k v b t)) (Q w)

def curve (X Q : Ω → E) (T : ℝ → Bool → ℝ) (t : ℝ) :=
  H e μ (signal row e k v b β₀ X Q t) (extend row S₀ (T t))

/-- The block scores can live on a different coupling. Only their norm
and their pairing with the moving signal enter the derivative. -/
structure Matches (X Q : Ω → E) (T : ℝ → Bool → ℝ) (u : ℝ) (s : Bool → Scores L) : Prop where
  fisher : ∀ l, ‖(s l).S‖ ^ 2 = ∑ j ∈ univ.filter (fun j => row j = some l),
    ∫ w, component e μ (signal row e k v b β₀ X Q u) (extend row S₀ (T u)) j w ^ 2 ∂μ.prod γ
  pair : ∀ l, ⟪(s l).S,(s l).Q⟫ = ∑ j ∈ univ.filter (fun j => row j = some l),
    ∫ w, component e μ (signal row e k v b β₀ X Q u) (extend row S₀ (T u)) j w *
      ⟪e j,Q w.1⟫ ∂μ.prod γ

variable (hX : Measurable X) (hi : MemLp X 2 μ) (hQ : Measurable Q) (hj : MemLp Q 2 μ)
    (hk : ∀ j, row j = none → 0 < S₀ j) {s : Bool → Scores L}

include hX hi hQ hj hk in
theorem curve_derivative {T : ℝ → Bool → ℝ}
    (ht : ∀ l, HasDerivAt (fun t => T t l) (-rate k v b u l) u)
    (hp : ∀ l, 0 < T u l)
    (hm : Matches row e μ k v b β₀ S₀ X Q T u s) :
    HasDerivAt (curve row e μ k v b β₀ S₀ X Q T) (∑ l, velocity k v b s u l) u := by
  have ha (l : Bool) : HasDerivAt (fun t => amp k v b t l) (speed k v b l) u := by
    refine ((((hasDerivAt_id' u).const_sub 1).const_mul (speed k v b l)).const_sub 1).congr_deriv ?_
    ring
  refine (H_path_coordinates e μ hX hi hQ hj
    (extend_derivative row β₀ ha) (extend_derivative row S₀ ht) (extend_pos row hk hp)).congr_deriv ?_
  rw [sum_rows]
  refine sum_congr rfl fun l _ => ?_
  rw [velocity,hm.fisher,hm.pair]
  rfl

variable (m : Smoothing k b) {δ : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)

include hX hi hQ hj hk m hv hg in
theorem actual_derivative (hu : u ∈ Set.Icc b.ell 1)
    (hm : Matches row e μ k v b β₀ S₀ X Q (variance k v b) u s) :
    HasDerivAt (curve row e μ k v b β₀ S₀ X Q (variance k v b))
      (∑ l, velocity k v b s u l) u :=
  curve_derivative row e μ k v b β₀ S₀ hX hi hQ hj hk (derivative k v b u)
    (variance_pos k v b m hv hg hu) hm

include hX hi hQ hj hk m hv hg in
theorem trial_derivative (hu : u ∈ Set.Icc b.ell 1)
    (hm : Matches row e μ k v b β₀ S₀ X Q (target k v b) u s) :
    HasDerivAt (curve row e μ k v b β₀ S₀ X Q (target k v b))
      (∑ l, velocity k v b s u l) u :=
  curve_derivative row e μ k v b β₀ S₀ hX hi hQ hj hk
    (T := target k v b) (fun l => EulerPath.T_deriv (base v l) (TwoRows.noise k v l) (speed k v b l) u)
    (target_pos k v b m hv hg hu) hm

end Six.EntranceReal.RealFlow
