import Six.FarCapacity

noncomputable section
namespace Six.Euler
open Label Real

variable {n : ℕ} {a b g P : ℝ}

theorem single_info (n : ℕ) : SingleInfo n := by
  intro u v α _ s a g q B ha hg hB he
  exact H_single_of s ha hg hB he (u.H_disclose v s a hg)

theorem pair_info (n : ℕ) : PairInfo n := by
  intro u v α β _ _ s t a g q ha hg hq
  exact u.H_pair v s t ha hg hq

theorem far_upper (hg : 0 < g) (hg' : g ≤ 1/8192) (hP : 0 ≤ P) (hM : 4097 ≤ g^2*P)
    (ha : a^2 = g) (hb : b^2 = g) :
    Letters.Operational.sumCapacity a b P P ≤
      if P ≤ star g then fifth g P else sixth g P :=
  far_upper_of hg hg' hP hM ha hb pair_info single_info

theorem sixth_upper (hg : 0 < g) (hg' : g ≤ 1/8192) (hP : 0 ≤ P)
    (hstar : star g ≤ P) (ha : a^2 = g) (hb : b^2 = g) :
    Letters.Operational.sumCapacity a b P P ≤ sixth g P :=
  far_capacity_of (far_sixth hg hg' hP hstar) (sixth_match hg hP)
    ha hb pair_info single_info

end Six.Euler
