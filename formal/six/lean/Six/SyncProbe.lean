import Six.SyncProbeJoin
import Six.SyncProbeScale
import Six.SyncProjectBase

/-! The auxiliary noisy reading makes it difficult to predict the
low displacement, uniformly in the dimension and the two words. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

open SyncJoin Sync FineDiagonal ShiftLaw
variable (s : Setup n m) (lam w : ℝ) (X Z : Word (n+m))
    {K C δ β r : ℝ}

local notation "E" => SyncLabel.power s.L Z
local notation "W" => Setup.highLoss n m Z
local notation "V" => sndMap n m ∘ Z.X
local notation "B" => SyncLabel.displacement s.L Z
local notation "k" => s.directHeat lam w
local notation "d" => s.oppositeHeat lam w

set_option maxHeartbeats 600000 in
theorem probe_active (hK : 0 ≤ K) (hC : 0 < C) (_hδ : 0 < δ)
    (hr : 1 ≤ r) (hs : 2*C ≤ r^2) (hsmall : K + 7*C ≤ δ*r)
    (hm : ∀ u, (∑ i, Z.p.prob i * exp ⟪u,(B) i⟫) ≤ exp (K*‖u‖^2/2))
    (hk : ∀ i, 0 < (k) i) (ho : ∀ i, 0 < (d) i)
    (hl : ∀ i, (k) (Fin.castAdd m i) ≤ C*(d) (Fin.castAdd m i)*s.a i)
    (hh : Nonempty (Fin m) → highDirect s lam w ≤ C*exp w) :
    (∑ i : Fin (n+m), ∫ z,
      pdf (mix X.p Z.p) (SyncProject.star (Sync.reading (s.run lam) X Z w) k (r^2)) z *
        (MMSE.estimate (mix X.p Z.p) (SyncProject.star (Sync.reading (s.run lam) X Z w) k (r^2))
          (fun ij => (B) ij.2 i) z)^2) ≤ δ * (E + W) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hB : 0 ≤ E := by rw [SyncLabel.power_eq]; exact energy_nonneg Z.p B
  have hx : energy Z.p B = E := (SyncLabel.power_eq s.L Z).symm
  have hI := bound X.p Z.p B (test s lam w (r^2) X Z)
    (A := C/r^2*E + 3*C/r^2*W) (c := 3*C/r^2) hp (by positivity) hm
    (fun l => receiver_info s lam w X Z hC hs hk ho hl hh l)
  rw [hx] at hI
  exact price hK hC hr hsmall hB (high_loss_nn Z) hI

set_option maxHeartbeats 600000 in
theorem probe (hK : 0 ≤ K) (hC : 0 < C) (hδ : 0 < δ)
    (hr : 1 ≤ r) (hs : 2*C ≤ r^2) (hsmall : K + 7*C ≤ δ*r)
    (hm : ∀ u, (∑ i, Z.p.prob i * exp ⟪u,(B) i⟫) ≤ exp (K*‖u‖^2/2))
    (hk : ∀ i, 0 < (k) i) (ho : ∀ i, 0 < (d) i)
    (hl : ∀ i, (k) (Fin.castAdd m i) ≤ C*(d) (Fin.castAdd m i)*s.a i)
    (hh : highDirect s lam w ≤ C*exp w) :
    (∑ i : Fin (n+m), ∫ z,
      pdf (mix X.p Z.p) (SyncProject.star (Sync.reading (s.run lam) X Z w) k (r^2)) z *
        (MMSE.estimate (mix X.p Z.p) (SyncProject.star (Sync.reading (s.run lam) X Z w) k (r^2))
          (fun ij => (B) ij.2 i) z)^2) ≤ δ * (E + W) := by
  exact probe_active s lam w X Z hK hC hδ hr hs hsmall hm hk ho hl (fun _ => hh)

set_option maxHeartbeats 600000 in
theorem probe_of_bounds {σ M : ℝ} (hK : 0 ≤ K) (hσ : 0 < σ) (hM : 0 < M) (hδ : 0 < δ)
    (hβ : 1 ≤ β) (hs : 2*(M/σ) ≤ β) (hsmall : K + 7*(M/σ) ≤ δ*√β)
    (hm : ∀ u, (∑ i, Z.p.prob i * exp ⟪u,(B) i⟫) ≤ exp (K*‖u‖^2/2))
    (hk : ∀ i, 0 < (k) i ∧ (k) i ≤ M) (ho : ∀ i, σ ≤ (d) i)
    (ha : ∀ i, 2 ≤ s.a i) :
    (∑ i : Fin (n+m), ∫ z,
      pdf (mix X.p Z.p) (SyncProject.star (Sync.reading (s.run lam) X Z w) k β) z *
        (MMSE.estimate (mix X.p Z.p) (SyncProject.star (Sync.reading (s.run lam) X Z w) k β)
          (fun ij => (B) ij.2 i) z)^2) ≤ δ * (E + W) := by
  have hp := zero_le_one.trans hβ
  have hc := div_pos hM hσ
  have he (i) : (k) i ≤ M/σ * (d) i :=
    (hk i).2.trans ((div_mul_cancel₀ M hσ.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (ho i) hc.le))
  have hl (i) : (k) (Fin.castAdd m i) ≤ M/σ * (d) (Fin.castAdd m i) * s.a i :=
    (he _).trans (le_mul_of_one_le_right (mul_nonneg hc.le (hσ.le.trans (ho _)))
      (by linarith only [ha i]))
  have hh : Nonempty (Fin m) → highDirect s lam w ≤ M/σ * exp w := by
    rintro ⟨i⟩
    have hu := he (Fin.natAdd n i)
    rw [high_direct,s.heat_high lam w i] at hu
    exact hu
  have hr : 1 ≤ √β := by simpa using Real.sqrt_le_sqrt hβ
  have hs' : 2*(M/σ) ≤ (√β)^2 := by rw [Real.sq_sqrt hp]; exact hs
  have h := probe_active s lam w X Z hK hc hδ hr hs' hsmall hm
    (fun i => (hk i).1) (fun i => hσ.trans_le (ho i)) hl hh
  rwa [Real.sq_sqrt hp] at h

theorem threshold (K C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in Filter.atTop, 1 ≤ r ∧ 2*C ≤ r^2 ∧ K + 7*C ≤ δ*r := by
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ),
    Filter.eventually_ge_atTop (√(2*C)),
    Filter.eventually_ge_atTop ((K+7*C)/δ)] with r hr hs hk
  exact ⟨hr,(Real.sqrt_le_iff.mp hs).2,by linarith only [(div_le_iff₀ hδ).mp hk]⟩

end Six.SyncProbe
