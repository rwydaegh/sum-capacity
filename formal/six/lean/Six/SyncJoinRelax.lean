import Six.SyncJoinFinite
import Six.SyncJoinTerminal

/-! A larger terminal value is admissible at every finite stage.
This permits degrading the mean observation after taking the limit,
without changing the original synchronization clocks. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncComplement
  Comparison PilotCharge Filter
open scoped Topology

variable {b : Base} {r : Margin b} {ε : ℝ} {a : Accuracy r ε}
    {I T T' P H D U W : ℝ}

theorem relax (h : Approximation a I T P H D U W) (ht : T ≤ T') :
    Nonempty (Approximation a I T' P H D U W) := by
  have he := h.exit_limit.add_const (T'-T)
  rw [show T + (T'-T) = T' by ring] at he
  refine ⟨⟨h.startLimit,h.entry,(fun t => h.exit t+(T'-T)),h.hot,h.energy,h.covSq,h.marginal,
    h.start_le,h.entry_limit,he,h.hot_limit,h.energy_limit,h.cov_limit,h.marginal_limit,?_⟩⟩
  filter_upwards [h.finite] with t ht'
  obtain ⟨w⟩ := ht'
  exact ⟨⟨w.path,w.x,w.heated,w.s,w.κ,w.I,w.control,w.signed,w.orthogonal,w.energy,w.marginal,
    w.power,w.hot,w.centered,w.covariance,w.decouple,w.smoothing,w.label,
    w.degrade.trans (le_add_of_nonneg_right (sub_nonneg.mpr ht)),w.gain,w.window⟩⟩

variable {n m : ℕ}

theorem fst_join {Ω : Type} (x : Ω → Space n) (y : Ω → Space m) :
    fstMap n m ∘ join x y = x := by
  funext ω
  exact congrArg Prod.fst ((unstack n m).apply_symm_apply (x ω,y ω))

theorem snd_join {Ω : Type} (x : Ω → Space n) (y : Ω → Space m) :
    sndMap n m ∘ join x y = y := by
  funext ω
  exact congrArg Prod.snd ((unstack n m).apply_symm_apply (x ω,y ω))

variable (x : Word n) (k : Constants) (d : Design x) (t : Labels x k d)
  {v : Reference} {i z : Row} (h : Record x k d t v i z)
  (c : Fin d.dimV → ℝ) (s : Setup d.dimK d.dimV) (q : Heats)

theorem finish_le (hθ : 0 < k.θ) (hT : 0 < s.T) (hw : 1+q.ξend ≤ s.kStar r.lam)
    (Q : Fin d.dimK → ℝ) (hq : ∀ l, 0 ≤ Q l) (he : s.P = fun l => Q l+k.θ) :
    s.finish (source x k d t h) (join (pilot x k d) (signal x k d t c)) r.lam ≤
      MeanDegrade.terminalInfo x k d t h s.T q c - FramePilotRef.atHeat x d Q (k.θ+s.T) := by
  rw [Setup.finish, fst_join, snd_join, he]
  exact measured_le x k d t h c hθ hT q hw (s.kStar_pos r.lam) Q hq

end Six.SyncJoin
