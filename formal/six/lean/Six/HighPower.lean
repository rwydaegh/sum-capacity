import Six.MeanDegradeSlots
import Six.MeanWindowLowSmall
import Six.SyncComplement

/-! # Uniform lower bounds for the two reference powers and upper bounds on the initial heats -/

noncomputable section
namespace Six.MeanDegrade

open Filter Real Comparison Comparison.TwoRows PhasePrice Letters.Channel
  SyncComplement
open scoped Topology

variable (k : Constants) (v : Reference) (b : Heats)

def largest := max (κ k v b) (v.g*CL v.p)

structure Limits (M D : ℝ) {base : Base} (m : Margin base) : Prop where
  private_large : M ≤ P0 v.g v.s+k.θ
  common_large : M ≤ v.p+k.θ
  small : largest k v b ≤ 1/1000
  warm : 0 < heat (largest k v b)
  start : largest k v b+2*heat (largest k v b) < D
  cost : largest k v b / heat (largest k v b)^2 ≤ m.c₀/8

theorem limits {M D : ℝ} (hM : 0 < M) (hD : 0 < D) {base : Base} (m : Margin base) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {v : Reference} {δ : ℝ}, Valid v δ → v.β ≤ v.α →
      v.α ≤ 10 → v.g = g → Limits k v b M D m := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hs := (heated_tendsto ht ht).mono_right nhdsWithin_le_nhds
  have hc : ∀ᶠ z : ℝ in 𝓝[>] 0, z/heat z^2 < m.c₀/8 ∧ z+2*heat z < D :=
    (heat_cost m ht).and (hs.eventually (gt_mem_nhds hD))
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  have hl : 0 < (10*((1+1)*M+1)*(1+M))⁻¹ := by positivity
  filter_upwards [MeanWindowLow.small k b (lt_min (half_pos hr) (by norm_num : (0:ℝ) < 1/1000)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (inv_pos.mpr hM))] with g hn hp hg
  intro v δ hv hβα hα he
  subst g
  have hsmall : largest k v b ≤ min (r/2) (1/1000) := hn hv hβα rfl
  have hpos : 0 < largest k v b := (κ_pos k v b hv).trans_le (le_max_left _ _)
  have he' := h (show largest k v b ∈ Set.Ioo 0 r from
    ⟨hpos,(hsmall.trans (min_le_left _ _)).trans_lt (half_lt_self hr)⟩)
  have hpp : 1 ≤ v.g*(P0 v.g v.s+k.θ) := (references k v hv false).1
  have hg' : v.g < M⁻¹ := hg
  rw [← one_div,lt_div_iff₀ hM] at hg'
  have hm := le_of_mul_le_mul_left (hg'.le.trans hpp) hv.hg
  have hq := low_large hM hv.hg (by linarith only [hv.hg']) hp hv.hp.le hα hv.hlow
  exact ⟨hm,hq.trans (le_add_of_nonneg_right k.θ_nonneg),hsmall.trans (min_le_right _ _),
    rpow_pos_of_pos hpos _,he'.2,he'.1.le⟩

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n)

theorem power_floor {M D : ℝ} {base : Base} {m : Margin base}
    (h : Limits k v b M D m) (i : Fin (pilotSize d w j)) :
    M ≤ FramePilotRef.powerAt x d w j v (FramePilotRef.power d w j v) i + k.θ := by
  obtain ⟨i,rfl⟩ := (slots d w j).surjective i
  cases i with
  | inl i => rw [private_power]; exact h.private_large
  | inr i => rw [common_power]; exact h.common_large

end Six.MeanDegrade
