import Six.HighTarget
import Six.HighContinuation
import Six.SyncJoinChoices

/-! # The finite tests use a single choice of the heats and error tolerances -/

noncomputable section
namespace Six.SyncJoin.Setup.Schedule

open Real Sync Set Filter SyncComplement MeasureTheory SyncSeparation

variable {B R : ℝ} {C : Calibration B R} {u : Schedule C}
  {n m : ℕ} {s : Setup n m} {S : Finset (Fin (n+m))} {P t : ℝ}

theorem Long.cover (hl : u.Long) (h : u.Fits s) : u.Cover s := by
  have he := hl u.M (u.δ/2) s.d le_rfl (half_pos u.hδ)
    (half_lt_self u.hδ) s.hd h.last
  rw [← h.total,add_sub_cancel_right] at he
  refine ⟨h,he.inside,?_⟩
  intro i
  have hi := hl _ _ _ (h.power i) (s.ht i) (h.start i) s.hd h.last
  rwa [← h.total,add_sub_cancel_right,← h.time] at hi

namespace Target

variable (h : u.Target s S P t) (q : u.Price)
local notation "M" => ceiling C.margin.lam
local notation "D" => M / lowerHeat u.r

include h in
theorem parameters (hN : q.N ≤ u.M) :
    s.Parameters C.accuracy S P q.β q.δ (weightCap u.r) M (3*D) (patch u.r) (gain s P t) := by
  obtain ⟨hi,hl,hr⟩ := h.integrated
  have hg : 0 ≤ ∫ w in patch u.r, gain s P t w := by
    linarith only [hl,C.ε_small]
  exact ⟨zero_lt_one.trans_le q.hβ,q.hδ.le,weightCap_nonneg _,by unfold ceiling; positivity,
    measurableSet_Icc,isCompact_Icc.measure_lt_top.ne,h.cover.inside,wide_patch u.hr,h.low,
    fun w hw => h.cover.direct w (wide_patch u.hr (J_wide hw)),
    fun w hw i _ => h.cover.weight w hw i,q.small,q.central,hi,hl,
    q.reference _ _ hg hr (hN.trans h.power)⟩

include h in
theorem bounds (hN : q.N ≤ u.M) :
    s.Bounds C.accuracy S P q.β q.δ (weightCap u.r) M (3*D) (patch u.r) (gain s P t)
      (lowerHeat u.r) := by
  refine ⟨h.parameters q hN,u.hM.trans_le h.power,q.hδ,by unfold ceiling; positivity,
    by unfold lowerHeat; positivity,q.hβ,q.noisy,q.cheap,h.cover.toFits.floor,
    h.cover.direct,h.cover.opposite,?_⟩
  intro w hw
  obtain ⟨k,hk,hk',hg,hk₁,hk₂,hk₃⟩ := h.selected w hw
  obtain ⟨z,hz,h₁,h₂,h₃,h₄,h₅⟩ := h.cover.continuation q w hw
  exact ⟨k,z,hk,hk',hg,hz,hk₁,hk₂,hk₃,h₁,h₂,h₃,h₄,h₅⟩

end Target
end Six.SyncJoin.Setup.Schedule
