import Six.Coarse
import Six.FarReplace

/-! The two descriptions of a crossed input are both splittings of the law
of the word. The coarse label has at most as much information about the
input as about the fine label from which it was drawn. -/

noncomputable section

namespace Six.Label
open Letters.Entropy Finset
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] {p : Law ι}

private theorem info_nonneg (q : Law ι) (k : ι → Law α) : 0 ≤ mutualInfo q k := by
  simpa only [mul_zero, sum_const_zero] using
    finite_test q k (fun _ _ => 0) (fun _ => by simp [q.total])

theorem Split.coarsen_inputInfo_le (s : Split p α) (v : Split s.weight β) :
    (s.coarsen v).inputInfo ≤ v.inputInfo := by
  let k := fun i => Six.Label.avg (s.forward i) v.forward
  have hi : mutualInfo p k = (s.coarsen v).inputInfo := by
    refine (s.coarsen v).info_of_joint k fun i b => ?_
    change p.prob i * (∑ u, (s.forward i).prob u * (v.forward u).prob b) =
      v.weight.prob b * ∑ u, (v.post b).prob u * (s.post u).prob i
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc, s.forward_joint, mul_right_comm, v.forward_joint, mul_assoc]
  have h := mutual_chain (reverse s.weight s.post) v.forward
  rw [v.forward_info, reverse_weight, s.avg_post] at h
  change v.inputInfo = mutualInfo p k + ∑ i, p.prob i * mutualInfo (s.forward i) v.forward at h
  rw [hi] at h
  exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (p.nonneg i) (info_nonneg (s.forward i) v.forward)) |>.trans_eq h.symm

theorem Split.coarsen_inputInfo_self (s : Split p α) (v : Split s.weight β) :
    (s.coarsen v).inputInfo ≤ s.inputInfo := by
  have h := mutual_chain v s.post
  rw [s.post_info] at h
  rw [← (s.coarsen v).post_info, h]
  exact le_add_of_nonneg_right (sum_nonneg fun b _ =>
      mul_nonneg (v.weight.nonneg b) (info_nonneg (v.post b) s.post))

end Six.Label

namespace Six.Word
open Six.Label
variable {n : ℕ} (x : Word n) {α : Type} [Fintype α]

/-- Every maximizing label admits a coarsening with the required second
moment and information bounds in the same word coordinates. -/
theorem exists_far_coarse (s : Split x.p α) (ho : s.Optimal x.X 4) :
    ∃ t : Split x.p α, t.outputInfo x.X ≤ s.outputInfo x.X ∧ 0 ≤ x.ell s t ∧
      t.inputInfo + s.inputInfo + x.ell s t / 32 ≤ 2*s.outputInfo x.X := by
  obtain ⟨v, hv⟩ := coarse_label s x.X ho
  refine ⟨s.coarsen v, ?_, x.ell_coarsen_nonneg s v, ?_⟩
  · linarith only [ho (s.coarsen v), s.coarsen_inputInfo_self v]
  · rw [x.ell_coarsen s v]
    linarith only [hv, s.coarsen_inputInfo_le v]

end Six.Word
