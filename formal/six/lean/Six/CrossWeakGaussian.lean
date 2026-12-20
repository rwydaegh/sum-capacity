import Six.CrossWeakSignal

/-! # The pushed-forward Gaussian law of the two crossed blocks -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel GaussianInputs Finset Frames Comparison Real DirectSim
  FrameLabel MeasureTheory ProbabilityTheory HeatBlocks FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (Space n)) (S T : Finset ι) (R W : ι → ℝ)

private theorem projected (s : Finset ι) (r : ι → ℝ) (z : Space n) :
    rootMap (DirectSim.basis (Fintype.card s)) (fun l => r ((Fintype.equivFin s).symm l).val)
      (project e s z) = take s (fun i => √(r i) * ⟪e i,z⟫) :=
  take_diag _ _ (fun i => √(r i)) (fun i => ⟪e i,z⟫) (fun _ => rfl)

theorem blocks_normal (hd : Disjoint S T) :
    MeasurePreserving (fun z => (take S (fun i => √(R i) * ⟪e i,z⟫),
      take T (fun i => √(W i) * ⟪e i,z⟫))) (normal n 1)
      ((LowAxes.block S R).prod (LowAxes.block T W)) := by
  have hp (s : Finset ι) (r : ι → ℝ) :
      MeasurePreserving (rootMap (DirectSim.basis (Fintype.card s))
        (fun l => r ((Fintype.equivFin s).symm l).val))
        (normal (Fintype.card s) 1) (LowAxes.block s r) := by
    refine ⟨(rootMap _ _).continuous.measurable,?_⟩
    simp only [normal, sqrt_one, one_smul, Measure.map_id']
    rfl
  have hh := ((hp S R).prod (hp T W)).comp (independent e S T 1 hd)
  simp only [Function.comp_def,Prod.map_apply,projected] at hh
  exact hh

variable {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q) (w : ℝ)
    (j : Bool) (a u : ℝ) (r t : d.Index → ℝ)

local notation "B" => weak d w j
local notation "A" => weak d w (!j)
local notation "H" => parts d w (!j)
local notation "U" => parts d w j

def crossB (i : d.Index) := (u / a * c i.1.val)^2 * t i

def crossH (i : d.Index) :=
  if tag d w i = (true,true) then u^2 * t i else (u*a)^2 * r i

theorem route_gaussian (ha : 0 < a) :
    MeasurePreserving (route d w j a u)
      ((LowAxes.block B r).prod (LowAxes.block H t))
      ((LowAxes.block A (crossB d a u t)).prod (LowAxes.block U (crossH d w a u r t))) := by
  let e₀ := first d w
  have hs := blocks_normal e₀ B H r t (weak_disjoint d w j)
  have hd : Disjoint (A) (U) := by
    simpa only [Bool.not_not] using weak_disjoint d w (!j)
  have ht := blocks_normal e₀ A U (crossB d a u t) (crossH d w a u r t) hd
  let sign := if u < 0 then (-1:ℝ) else 1
  have hu : sign * |u| = u := by
    unfold sign
    split
    · rename_i h; rw [abs_of_neg h]; ring
    · rename_i h; rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have hn := GaussianInputs.scale (n := n) sign (by norm_num : (0:ℝ) ≤ 1)
  have hsq : sign^2 * 1 = 1 := by unfold sign; split <;> norm_num
  rw [hsq] at hn
  have hp := ht.comp hn
  refine ⟨route_meas d w j a u,?_⟩
  rw [← hs.map_eq, Measure.map_map (route_meas d w j a u) hs.measurable]
  refine Eq.trans ?_ hp.map_eq
  congr 1
  funext z
  apply Prod.ext <;> simp only [Function.comp_apply,route]
  · apply take_congr
    intro i hi
    rw [get_take _ _ _ (private_high d w j hi), crossB, sqrt_mul (sq_nonneg _),
      sqrt_sq_eq_abs,abs_mul, abs_div,abs_of_pos ha, abs_of_pos (s_c i.1.val).2.1,
      real_inner_smul_right]
    linear_combination -(c i.1.val * √(t i) * ⟪e₀ i,z⟫ / a) * hu
  · apply take_congr
    intro i hi
    rw [crossH,real_inner_smul_right]
    rcases shared_or_private d w j i hi with ⟨he,h⟩|⟨he,h⟩
    · rw [ite_eq_left he, ite_eq_left he, get_take _ _ _ h, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]
      linear_combination -(√(t i) * ⟪e₀ i,z⟫) * hu
    · rw [ite_eq_right he, ite_eq_right he, get_take _ _ _ h, sqrt_mul (sq_nonneg _),
        sqrt_sq_eq_abs, abs_mul, abs_of_pos ha]
      linear_combination -(a * √(r i) * ⟪e₀ i,z⟫) * hu

end Six.CrossWeak
