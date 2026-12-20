import Six.EntranceRealPadding
import Six.HeatBlocksLaw

/-! The sign of the physical coefficient can be absorbed in standard
Gaussian noise. Keeping the full residual of the other word thus
realizes the shared noise of the receiver at effective heat S/g. -/

noncomputable section
namespace Six.EntranceReal.Padding

open MeasureTheory ProbabilityTheory HeatBlocks FineRotation Letters Letters.Channel
  ResidualProject Finset Real
open scoped RealInnerProductSpace

variable {n m l : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (S : Finset (Fin n)) (h : Fin m ≃ ↥S)
    (L : Space l →ₗ[ℝ] Space m)

theorem scalar_law (c : ℝ) (hc : c^2 = 1) :
    MeasurePreserving (fun z : Space l => c • z) (stdGaussian _) (stdGaussian _) := by
  let f := EuclideanSpace.basisFun (Fin l) ℝ
  have hh := mix_law f (a := fun _ => c) (b := fun _ => 0)
    (fun _ => by simp [hc])
  have he : mix f (fun _ => c) (fun _ => 0) = (fun z : Space l => c • z) ∘ Prod.fst := by
    funext z
    simp [mix,diag_const]
  have hm : Measurable (fun z : Space l => c • z) := measurable_id.const_smul c
  refine ⟨hm,?_⟩
  have ht := hh.map_eq
  rw [he,← Measure.map_map hm measurable_fst,← Measure.fst,Measure.fst_prod] at ht
  exact ht

def signal (a : ℝ) (z : Space l) := a • pad e S h (L z)
def noise (c : ℝ) (z : Space l × Space n) := pad e S h (L (c • z.1)) + rest e S z.2

set_option maxHeartbeats 550000 in
theorem noise_law (hL : MeasurePreserving L (stdGaussian _) (stdGaussian _))
    (hR : MeasurePreserving (read e S h) (stdGaussian _) (stdGaussian _))
    (c : ℝ) (hc : c^2 = 1) :
    MeasurePreserving (noise e S h L c) ((stdGaussian (Space l)).prod (stdGaussian (Space n)))
      (stdGaussian (Space n)) := by
  have hm : Measurable (fun z : Space l × Space n => pad e S h (L z.1) + rest e S z.2) := by
    fun_prop
  have hh := ((padded_law e S h L hL hR).measurePreserving hm).comp
    ((scalar_law (l := l) c hc).prod (MeasurePreserving.id (stdGaussian (Space n))))
  exact hh

variable (f : OrthonormalBasis (Fin l) ℝ (Space l)) {a g s t : ℝ}

theorem scale_sq (ha : a^2 = g) (hg : 0 < g) (hs : 0 < s) :
    (a * √(s/g) / √s)^2 = 1 := by
  rw [div_pow,mul_pow,ha,sq_sqrt hs.le,sq_sqrt (div_pos hs hg).le]
  field_simp

theorem combine (T : Fin n → ℝ) (hT : ∀ i, T i = if i ∈ S then s else t)
    (hs : 0 < s) (x : Space l) (z : Space l × Space n) :
    signal e S h L a (x + rootMap f (fun _ => s/g) z.1) +
        rest e S (√t • z.2) =
      signal e S h L a x +
        rootMap e T (noise e S h L (a * √(s/g) / √s) z) := by
  simp only [signal,noise,rootMap,diag_const,map_add,map_smul,smul_add,add_assoc]
  refine congrArg (fun z : Space n => a • pad e S h (L x) + z) ?_
  apply e.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply,inner_add_right,real_inner_smul_right,
    rest,diag_inner,hT]
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi,zero_mul,mul_zero,add_zero]
    have hh := sqrt_pos.mpr hs
    field_simp
  · simp only [ite_eq_right hi,private_zero e S h i hi,mul_zero,zero_add,one_mul]

end Six.EntranceReal.Padding
