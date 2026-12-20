import Six.SyncProjectAlgebra
import Six.SyncProjectNoise

/-! Express both errors as a coordinate of the reading minus a
posterior estimate. The change in the estimated scalar accounts
for the part of the original noise removed by the rotation. -/

noncomputable section
namespace Six.SyncProject

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  SyncJoin MMSE Real Finset

variable {n : ℕ} {ι κ : Type}

def weighted (U V : ι → Space n) (i : Fin n) (h s : ℝ) (j : ι) :=
  (1+h)*U j i + (s-h)*V j i

def adjust (U : ι → Space n) (f : ι → ℝ) (i : Fin n) (r : ℝ) (j : ι) :=
  f j - (1-r^2) * U j i

private theorem scalar (h s y u v β t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (he : β = r^2 - t^2) :
    (1+h)*t*((y-t/r*u)/r) - h*(r*y-β*((y-t/r*u)/r))/t - (s-h)*v =
      t/r*y - ((1+h)*u + (s-h)*v - (1-(t/r)^2)*u) := by
  rw [he]
  field_simp
  ring

variable [Fintype ι] [Fintype κ] (p : Law ι) (q : Law κ)
    (U V : ι → Space n) (K : Fin n → ℝ) (β : ℝ) (i : Fin n)

private theorem affine (F : ι → Space n) (h s : ℝ) (y : Space n) :
    estimate p F (weighted U V i h s) y =
      (1+h)*estimate p F (fun j => U j i) y +
      (s-h)*estimate p F (fun j => V j i) y := by
  simp only [estimate,weighted,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem residual_eq (x : ι → Space n) (z : κ → Space n) (h s : Fin n → ℝ) (y : Space n) :
    Sync.residual p q x z h s y i =
      y i - estimate (ShiftLaw.mix p q) (Sync.sumCenters x z)
        (weighted (Sync.sumCenters x z) (fun j => z j.2) i (h i) (s i)) y := by
  simp only [Sync.residual,mean_coord]
  congr 1
  simp only [estimate,weighted,Sync.sumCenters,PiLp.add_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem Q_eq (h s : ℝ) (hk : ∀ i, 0 < K i) (hb : 0 ≤ β) (y : Space n) :
    Q p U V K β i h s y = a K β i * y i - estimate p (star U K β)
      (adjust U (weighted U V i h s) i (a K β i)) y := by
  let F := star U K β
  have he (f : ι → ℝ) : estimate p F (adjust U f i (a K β i)) y =
      estimate p F f y - (1-(a K β i)^2) * estimate p F (fun j => U j i) y := by
    simp only [estimate,adjust,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hp := add_pos_of_pos_of_nonneg (hk i) hb
  have hb' : β = (√(K i+β))^2 - (√(K i))^2 := by
    rw [sq_sqrt hp.le,sq_sqrt (hk i).le,add_sub_cancel_left]
  erw [Q,score_eq,actual,posterior,he,affine,a_eq K β hk hb]
  exact scalar h s (y i) _ _ β _ _ (sqrt_pos.mpr (hk i)) (sqrt_pos.mpr hp) hb'

end Six.SyncProject
