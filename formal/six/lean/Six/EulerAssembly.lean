import Six.EulerCompact
import Six.FarFinal

/-! All gain restrictions in the compact-power comparison come before
the choice of the code. The comparison only uses optimality of the
label, so each sender may choose any maximizing split. -/
noncomputable section
namespace Six.Euler
open Letters Letters.ShiftLaw Label FineInformation Real Filter Topology

variable {g P q ξ η r δ ρ : ℝ}

/-- The two Gaussian observations of the class mean used to control
the lost information. -/
def MeanComparisons (g P q ξ η r δ : ℝ) : Prop :=
  ∀ {n : ℕ} (u : Word n) {α : Type} [Fintype α] (p : Split u.p α),
    p.Optimal (units (√r) u.X) (1+δ) → (∀ i, 0 < p.weight.prob i) →
    Competition (cleanAt u p) (fun s => u.condD p s q) (mmse u p) p.inputInfo q r δ ∧
    Continuation (cleanAt u p (1+ξ))
      ((u.meanWord p).H (tau g (B g P q) η) - n*log (tau g (B g P q) η))
      ξ ((q+(1+ξ))*u.condD p (1+ξ) q)

theorem Window.capacity_of (w : Window g P q ξ η r δ ρ) {a b : ℝ}
    (ha : a^2 = g) (hb : b^2 = g) (hc : MeanComparisons g P q ξ η r δ) :
    Letters.Operational.sumCapacity a b P P ≤ fifth g P := by
  apply capacity_of_total ha hb w.hg w.power w.power
  intro n _ u v hu hv
  obtain ⟨α, _, p, ho, hp, hn⟩ := exists_optimal (units (√r) u.X) (1+δ) u.p
  obtain ⟨β, _, p', ho', hp', hn'⟩ := exists_optimal (units (√r) v.X) (1+δ) v.p
  obtain ⟨hc₁,hd₁⟩ := hc u p ho hp
  obtain ⟨hc₂,hd₂⟩ := hc v p' ho' hp'
  exact w.fine_total u v p p' ha hb hu hv hn hn' hc₁ hc₂ hd₁ hd₂ (pair_info n)

theorem high_of (ε : ℝ) (hε : 0 < ε)
    (hc : ∀ {g P q ξ η r δ ρ : ℝ}, Window g P q ξ η r δ ρ → MeanComparisons g P q ξ η r δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {a b P : ℝ}, a^2 = g → b^2 = g → 0 ≤ P →
      Real.exp 1 + ε ≤ g^2*P → Letters.Operational.sumCapacity a b P P ≤
        if P ≤ star g then fifth g P else sixth g P := by
  obtain ⟨ξ,η,r,δ,ρ,hwindow⟩ := window_exists ε hε
  filter_upwards [hwindow,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8192))] with g hw hg hg'
  intro a b P ha hb hP hm
  rcases le_total (g^2*P) 4097 with hl | hu
  · have w := hw P hP hm hl
    rw [ite_eq_left w.below]
    exact w.capacity_of ha hb (hc w)
  · exact far_upper hg (le_of_lt hg') hP hu ha hb

end Six.Euler
