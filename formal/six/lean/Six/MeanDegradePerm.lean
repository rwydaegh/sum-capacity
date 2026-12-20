import Six.SyncJoinPair
import Six.MeanDegradePacking

/-! A coordinate permutation into two blocks. Diagonal Gaussian laws
split into the corresponding product with no restriction on dimension. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real SyncJoin HeatBlocks
open scoped ENNReal

variable {a l p : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)

def perm : Space p ≃ₗᵢ[ℝ] Space (a+l) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (e.symm.trans finSumFinEquiv)

def split : Space p ≃ᵐ Space a × Space l :=
  (perm e).toMeasurableEquiv.trans (pack a l).symm

theorem split_left (z : Space p) (i : Fin a) : (split e z).1 i = z (e (.inl i)) := by
  change z (e (finSumFinEquiv.symm (Fin.castAdd l i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]

theorem split_right (z : Space p) (i : Fin l) : (split e z).2 i = z (e (.inr i)) := by
  change z (e (finSumFinEquiv.symm (Fin.natAdd a i))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]

theorem split_add (x y : Space p) : split e (x+y) = split e x + split e y :=
  (map_add ((unstack a l).toContinuousLinearMap.comp (perm e).toContinuousLinearEquiv.toContinuousLinearMap) x y)

theorem split_std :
    MeasurePreserving (split e) (stdGaussian (Space p))
      ((stdGaussian (Space a)).prod (stdGaussian (Space l))) := by
  have hp : MeasurePreserving (pack a l) ((stdGaussian (Space a)).prod (stdGaussian (Space l)))
      (stdGaussian (Space (a+l))) := ⟨(pack a l).measurable,pack_std a l⟩
  have hm : MeasurePreserving (perm e) (stdGaussian (Space p)) (stdGaussian (Space (a+l))) :=
    ⟨(perm e).continuous.measurable,stdGaussian_map _⟩
  exact (hp.symm (pack a l)).comp hm

theorem split_gaussian (q : Fin p → ℝ) (A : Fin a → ℝ) (L : Fin l → ℝ)
    (ha : ∀ i, q (e (.inl i)) = A i) (hl : ∀ i, q (e (.inr i)) = L i) :
    MeasurePreserving (split e) (gaussian (axes p) q)
      ((gaussian (axes a) A).prod (gaussian (axes l) L)) := by
  have hm := (rootMap (axes a) A).continuous.measurable
  have hn := (rootMap (axes l) L).continuous.measurable
  refine ⟨(split e).measurable,?_⟩
  rw [gaussian,gaussian,gaussian,Measure.map_prod_map _ _ hm hn,
    Measure.map_map (split e).measurable (rootMap _ _).continuous.measurable,
    ← (split_std e).map_eq, Measure.map_map (hm.prodMap hn) (split e).measurable]
  congr 1
  funext z
  apply Prod.ext <;> ext i <;>
    simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,split_left,split_right,
      root_apply,ha,hl]

theorem split_normal (q : Fin p → ℝ) (A L : ℝ)
    (ha : ∀ i, q (e (.inl i)) = A) (hl : ∀ i, q (e (.inr i)) = L) :
    MeasurePreserving (split e) (gaussian (axes p) q)
      ((normal a A).prod (normal l L)) := by
  simpa only [FineBlock.gaussian_const] using split_gaussian e q (fun _ => A) (fun _ => L) ha hl

end Six.MeanDegrade
