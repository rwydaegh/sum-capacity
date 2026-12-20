import Six.CrossWeakScales
import Six.DirectSimFrame

/-!
# Reordering the blocks of the interfering word

Both pairs of outputs use the indices of the common frame. The first
block on the receiving side reads only private high coordinates. The
private coordinates of its second block read only the weak coordinates.
-/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Finset Frames FrameCov FrameBridge Comparison DirectSim FrameLabel
open scoped Classical RealInnerProductSpace

variable {ι : Type} (S : Finset ι)

def take (f : ι → ℝ) : Space (Fintype.card S) :=
  WithLp.toLp 2 (fun i => f ((Fintype.equivFin S).symm i).val)

def get (x : Space (Fintype.card S)) (i : ι) :=
  if hi : i ∈ S then x (Fintype.equivFin S ⟨i,hi⟩) else 0

theorem take_sq (f : ι → ℝ) :
    ‖take S f‖^2 = ∑ i ∈ S, f i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← Equiv.sum_comp (Fintype.equivFin S) (fun i => (take S f i)^2)]
  simp only [take,WithLp.ofLp_toLp,Equiv.symm_apply_apply]
  exact S.sum_attach (fun i => f i ^ 2)

theorem take_get (x : Space (Fintype.card S)) : take S (get S x) = x := by
  ext i
  simp [get,take]

theorem get_take (f : ι → ℝ) (i : ι) (hi : i ∈ S) : get S (take S f) i = f i := by
  simp [get,take,hi]

theorem get_sq (x : Space (Fintype.card S)) :
    (∑ i ∈ S, get S x i ^ 2) = ‖x‖^2 := by rw [← take_sq, take_get]

theorem take_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω → ι → ℝ}
    (hf : ∀ i, Measurable (fun ω => f ω i)) : Measurable (fun ω => take S (f ω)) := by
  exact (MeasurableEquiv.toLp 2 _).measurable.comp
    (Measurable.of_eval fun i => hf ((Fintype.equivFin S).symm i).val)

theorem get_meas (i : ι) : Measurable (fun x => get S x i) := by
  unfold get
  by_cases h : i ∈ S <;> simp only [h,↓reduceDIte] <;> fun_prop

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (a u : ℝ)

local notation "B" => weak d w j
local notation "A" => weak d w (!j)
local notation "T" => parts d w (!j)
local notation "U" => parts d w j
local notation "X" => Space (Fintype.card B) × Space (Fintype.card T)
local notation "Y" => Space (Fintype.card A) × Space (Fintype.card U)

theorem private_high : (A) ⊆ T := by
  intro i hi
  rw [parts,mem_filter]
  exact ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; cases j <;> rfl⟩

theorem shared_or_private (i : d.Index) (hi : i ∈ U) :
    (tag d w i = (true,true) ∧ i ∈ T) ∨ (tag d w i ≠ (true,true) ∧ i ∈ B) := by
  simp only [weak,parts,mem_filter,mem_univ,true_and] at hi ⊢
  generalize tag d w i = p at hi ⊢
  obtain ⟨s₁,s₂⟩ := p
  cases s₁ <;> cases s₂ <;> cases j <;> simp_all

def route (z : X) : Y :=
  (take A (fun i => u/a * c i.1.val * get T z.2 i),
    take U (fun i => if tag d w i = (true,true)
      then u * get T z.2 i else u*a * get B z.1 i))

theorem route_meas : Measurable (route d w j a u) := by
  refine Measurable.prodMk (take_meas _ (fun i =>
    ((get_meas T i).comp measurable_snd).const_mul _)) (take_meas _ ?_)
  intro i

  split
  · exact ((get_meas T i).comp measurable_snd).const_mul _
  · exact ((get_meas B i).comp measurable_fst).const_mul _

theorem route_add (z y : X) :
    route d w j a u (z+y) = route d w j a u z + route d w j a u y := by
  have he {I : Type} (R : Finset I) (x y : Space (Fintype.card R)) (i : I) :
      get R (x+y) i = get R x i + get R y i := by
    unfold get
    split <;> simp
  apply Prod.ext <;> ext i <;>
    simp only [route,take,WithLp.ofLp_toLp,PiLp.add_apply,Prod.fst_add,Prod.snd_add,he,mul_add]
  split <;> rfl

end Six.CrossWeak
