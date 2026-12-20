import Six.EntranceRealMeasured
import Six.EntranceRealDrawMoments

/-! Independent centered symbols have additive energy in each active
coordinate. Reading and reinserting the shared coordinates preserves
the energy of the interfering word exactly. -/

noncomputable section
namespace Six.EntranceReal.Pair
open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory HeatBlocks Finset Real ResidualProject
open scoped RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n l m : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (p : Law ι) (q : Law κ) (X : ι → Space n) (Y : κ → Space n) (a : ℝ)

theorem centered :
    center (mix p q) (signal X Y a) =
      fun z => center p X z.1 + a • center q Y z.2 := by
  have hm : (∑ z, (mix p q).prob z • signal X Y a z) =
      (∑ i, p.prob i • X i) + a • (∑ j, q.prob j • Y j) := by
    rw [Fintype.sum_prod_type]
    simp only [signal,mix,mul_smul,smul_add,sum_add_distrib,← smul_sum,
      ← sum_smul,q.total,p.total,one_smul,smul_comm _ a]
  funext z
  rw [center,hm,signal,center,center,smul_sub]
  abel

theorem joined_energy (i : Fin n) :
    energy e (mix p q) (center (mix p q) (signal X Y a)) i =
      energy e p (center p X) i + a^2 * energy e q (center q Y) i := by
  have hq : (∑ j, q.prob j * ⟪e i,center q Y j⟫) = 0 := by
    simp only [← real_inner_smul_right,← inner_sum,center,smul_sub,
      sum_sub_distrib,← sum_smul,q.total,one_smul,sub_self,inner_zero_right]
  have he (r : ℝ) :
      (∑ j, q.prob j * (r + a * ⟪e i,center q Y j⟫)^2) =
      r^2 + a^2 * energy e q (center q Y) i := by
    have hh (j : κ) : q.prob j * (r + a * ⟪e i,center q Y j⟫)^2 =
        q.prob j * r^2 + (2*r*a)*(q.prob j * ⟪e i,center q Y j⟫) +
          a^2*(q.prob j * ⟪e i,center q Y j⟫^2) := by ring
    simp only [hh,sum_add_distrib,← sum_mul,← mul_sum,hq,mul_zero,add_zero,q.total,
      one_mul,energy]
  rw [centered,energy,Fintype.sum_prod_type]
  simp only [mix,inner_add_right,real_inner_smul_right,mul_assoc,← mul_sum,he,
    mul_add,sum_add_distrib]
  rw [← sum_mul,p.total,one_mul]
  rfl

theorem read_energy (S : Finset (Fin n)) (h : Fin m ≃ ↥S) :
    (∑ i ∈ S, energy e p (center p X) i) =
      ∑ j, p.prob j * ‖read e S h (center p X j)‖^2 := by
  simp only [energy,read_sq,mul_sum]
  rw [sum_comm]

theorem projected_energy (S : Finset (Fin n)) (h : Fin m ≃ ↥S)
    (f : OrthonormalBasis (Fin l) ℝ (Space l))
    (R : Finset (Fin l)) (g : Fin m ≃ ↥R) (V : ι → Space l) :
    (∑ i ∈ S, energy e p (center p (fun j => Padding.pad e S h (read f R g (V j)))) i) =
      ∑ i ∈ R, energy f p (center p V) i := by
  rw [read_energy e p _ S h,read_energy f p _ R g]
  simp only [center,map_sub,map_sum,map_smul,Padding.read_pad]

end Six.EntranceReal.Pair
