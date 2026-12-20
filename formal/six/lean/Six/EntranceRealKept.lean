import Six.FrameOutput
import Six.FineDecayBlocks

/-! Initial heating at a receiver. Only A and L are heated. The
subtracted term is the Gaussian cross entropy of these two coordinates,
so the divergence of their joint law is retained. -/

noncomputable section
namespace Six.EntranceReal.Kept

open Letters.Channel Real FrameCov HeatBlocks Comparison PhasePrice FrameOutput Finset

variable {n : ℕ} {ι : Type} [Fintype ι] (x y : Word n)
    (e : OrthonormalBasis ι ℝ (Space n)) (z : ι → Bool × Bool)
    (k : Constants) (v : Reference) {δ a : ℝ}

def term (g R X Y t : ℝ) :=
  log (R+t) + (X+g*Y+(g+t))/(R+t) - 1

def cross (t : ℝ) :=
  (∑ l, if z l = (true,false) then term v.g (K0 v.g v.s v.t)
    (axisPower x (e l)) (axisPower y (e l)) t else 0) +
  ∑ l, if z l = (false,false) then term v.g (KL v.g v.p)
    (axisPower x (e l)) (axisPower y (e l)) t else 0

def heated (l : ι) := if (z l).2 then v.g else v.g+k.θ

def psi (a : ℝ) :=
  HeatBlocks.H e (x.join y a).p (x.join y a).X (heated z k v) - cross x y e z v k.θ

private theorem regroup (X Y : ι → ℝ) :
    (∑ l, (log (reference v (z l).1 (z l).2) +
      (X l + v.g * Y l + v.g) / reference v (z l).1 (z l).2 - 1)) -
    (∑ l, (log (reference v (z l).1 (z l).2 - v.g + heated z k v l) +
      (X l + v.g * Y l + heated z k v l) /
        (reference v (z l).1 (z l).2 - v.g + heated z k v l) - 1)) =
    ((∑ l, if z l = (true,false) then term v.g (K0 v.g v.s v.t) (X l) (Y l) 0 else 0) +
      ∑ l, if z l = (false,false) then term v.g (KL v.g v.p) (X l) (Y l) 0 else 0) -
    ((∑ l, if z l = (true,false) then term v.g (K0 v.g v.s v.t) (X l) (Y l) k.θ else 0) +
      ∑ l, if z l = (false,false) then term v.g (KL v.g v.p) (X l) (Y l) k.θ else 0) := by
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  unfold heated
  obtain ⟨p,q⟩ := z l
  cases p <;> cases q <;> simp [reference,term,← add_assoc]

/-- At the original output the entropy is evaluated under the actual
joined word. The heated observation retains the original cross sign. -/
theorem start (hv : Valid v δ) (ha : a^2 = v.g) :
    (x.join y a).H v.g ≤ cross x y e z v 0 + psi x y e z k v a := by
  let R (l : ι) := reference v (z l).1 (z l).2
  have hh : HeatBlocks.D e (x.join y a).p (x.join y a).X (fun l => R l-v.g) (heated z k v)
      ≤ FrameOutput.divergence x y e v.g a R := by
    refine D_order e _ _ _ (fun _ => v.g) _ (fun _ => hv.hg) ?_ ?_
    · intro l
      rw [sub_add_cancel]
      exact reference_pos v hv _ _
    · intro l
      unfold heated
      split
      · exact le_rfl
      · exact le_add_of_nonneg_right k.θ_nonneg
  have he (l : ι) : energy e (x.join y a).p (x.join y a).X l =
      axisPower x (e l) + v.g * axisPower y (e l) := by
    rw [← ha,← join_axis,axisPower_sum]
    rfl
  rw [divergence_eq x y e hv.hg ha, HeatBlocks.D] at hh
  simp only [he,R] at hh
  have hc := regroup z k v (fun l => axisPower x (e l)) (fun l => axisPower y (e l))
  unfold psi cross
  linarith only [hh,hc]

end Six.EntranceReal.Kept
