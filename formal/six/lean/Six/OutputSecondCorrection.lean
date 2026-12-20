import Six.OutputSecondGaussian
import Six.OutputSecondRotate

/-! The rotation correction charged to the interfering row. Conditional
on all its disclosures, the primed high reading consists of a known
mean and an independent innovation. The rotated reading is predicted
from that mean and the mean of the other paired coordinate. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Real
  FineRotation Frames OutputError Comparison PhasePrice
open scoped ENNReal

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → U} {m n : ℕ}
    {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (e : OrthonormalBasis (active d w j) ℝ (Space m))
    {X X' G Z R : Ω → Space m} {M D : U → Space m}
    {k : Constants} {v : Reference} {u : Row} {f : Frame}

local notation "c" => cosine d w j
local notation "s" => sine d w j
local notation "t" => v₀ k.θ (OutputError.d v.g)

theorem correction (hg : 0 < v.g) (ht : k.θ < 1)
    (hB : f.B = Frames.B d w) (hs : Measurable S)
    (hx : Measurable X) (hx' : MemLp X 2 μ) (hk : conditionalKL μ X S 1 ≠ ∞)
    (hm : Measurable M) (hd : Measurable D)
    (hm' : MemLp (M ∘ S) 2 μ) (hd' : MemLp (D ∘ S) 2 μ)
    (hG : MeasurePreserving G μ (stdGaussian (Space m)))
    (hZ : MemLp Z 2 μ) (hZ₀ : (∫ z, diag e s (Z z) ∂μ) = 0)
    (hZ₁ : (∫ z, ‖diag e s (Z z)‖^2 ∂μ) ≤ Frames.B d w)
    (hR : MemLp R 2 μ) (hε : (∫ z, ‖R z‖^2 ∂μ) ≤ u.eB)
    (hi : IndepFun G S μ) (hj : IndepFun G (fun z => R z + Z z) μ) (hl : IndepFun Z R μ)
    (h₁ : ∀ z, X' z = √t • G z + M (S z))
    (h₂ : ∀ z, X z = diag e c (X' z) + diag e s (R z + Z z + D (S z))) :
    conditionalH μ X S 1 - conditionalH μ X' S 1 ≤ rotation k v f u := by
  have ht' : 0 < t :=
    inv_pos.mpr (add_pos (one_div_pos.mpr (sub_pos.mpr ht))
      (one_div_pos.mpr (OutputError.d_pos hg)))
  let predict := fun z => diag e c (M z) + diag e s (D z)
  have hp : Measurable predict :=
    ((diag e c).measurable.comp hm).add ((diag e s).measurable.comp hd)
  have hp' : MemLp (predict ∘ S) 2 μ :=
    (hm'.continuousLinearMap_comp (diag e c)).add (hd'.continuousLinearMap_comp (diag e s))
  have he (z) : X z - predict (S z) = diag e c (√t • G z) + diag e s (R z + Z z) := by
    rw [h₂,h₁,map_add, map_add (diag e s) (R z + Z z)]
    unfold predict
    abel
  have ha := rotated_given d w j e ht'.le hG hZ hR hZ₀ hZ₁ hj hl hε
  have hu : (∫ z, ‖X z - predict (S z)‖^2 ∂μ) ≤ m*t + (1-t)*f.B + u.eB := by
    simp_rw [he,hB]
    exact ha
  have hb := cap_prediction ht' one_pos hs hx hp hx' hp' hk hu
  rw [(innovation_entropy ht' one_pos hs hm hm' hG hi h₁).2]
  exact sub_le_iff_le_add'.mpr hb

end Six.OutputSecond

