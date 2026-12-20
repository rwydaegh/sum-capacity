import Six.HighTransitions
import Six.PaperFormulas
import Six.PaperAttainment

/-! # The capacity statement for one family of transition powers -/

noncomputable section
namespace Six

open Filter Real Set Letters.Operational
open scoped Topology

/-- All six closed ranges use the same plan. In particular the fourth
formula is an attained maximum over the schedules in the paper. -/
def AllPowers (T : Transitions) (g : ℝ) : Prop :=
  ∃ D : Plan g, T.agree D ∧
    (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
      D.mPlus < g^2*star g) ∧
    (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus →
      sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
    ∀ a b : ℝ, a^2 = g → b^2 = g →
      PaperFormulas D a b ∧
      (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
        sumCapacity a b P P = D.rate (g^2*P) ∧
        IsGreatest (PaperFourth.sums g P) (sumCapacity a b P P)) ∧
      (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
        D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus))

theorem Joins.Master.all_powers (H : Joins.Master) :
    ∃ T : Transitions, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → AllPowers T g := by
  obtain ⟨T,hw⟩ := H.uniform
  obtain ⟨g₀,h₀,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hw
  refine ⟨T,g₀,h₀,?_⟩
  intro g hg hg'
  obtain ⟨D,ht,hsep,hD⟩ := h (show g ∈ Ioo 0 g₀ from ⟨hg,hg'⟩)
  refine ⟨D,ht,D.transitions,fun _ hm => Separate.strict_loss D hsep hm,?_⟩
  intro a b ha hb
  have hc := fun P hp => hD a b P ha hb hp
  refine ⟨PaperFormulas.of_capacity D ha hb hc,?_,fun _ _ hp hq => D.turns hc hp hq⟩
  intro P hp
  refine ⟨D.achieves ha hb hp,hc P hp,?_,?_⟩
  · rw [hc P hp]
    exact PaperAttainment.mem D hp
  intro R hR
  rcases hp.eq_or_lt with he|hl
  · subst P
    exact (PaperAttainment.zero_bound hR).trans (sumCapacity_nonneg a b le_rfl le_rfl)
  exact PaperFourth.le_sumCapacity ha hb hl hR

end Six
