import Six.WeakMinimum

/-! # Joint payment for the weak and common low blocks

The two changes of observation can be coupled on separate spaces.
Only the observed pair has to agree in law. The joint extension gives
the cost for the entropy comparison and the independent marginals
needed in the other receiver's coupling.
-/

noncomputable section
namespace Six.WeakNoise

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameCov Frames Finset CostLow TerminalRows WeakTransport LowShift
open scoped Classical

variable (k : Constants) (v : Reference) (b : Heats) {δ : ℝ}

theorem uniform (hv : Valid v δ) : v.t + variance k v b ≤ b.D + 19 := by
  rw [variance_eq k v b hv.hg]
  linarith only [hv.near.t_hi, (abs_lt.mp hv.near.s_close).2, Real.exp_one_lt_three,
    hv.hδ, hv.hg', mul_le_mul_of_nonneg_left k.θ_le hv.hg.le]

variable {n m p : ℕ} (x y : Word n)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a : ℝ) {f : Frame} {i z : Row}
    {A B C Ω Ξ : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ν : Measure B) [IsProbabilityMeasure ν]
    (N : Measure C) [IsProbabilityMeasure N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {σ : Measure (A × Space p)} [IsProbabilityMeasure σ]

local notation "S" => weakSet x y k v d j
local notation "l" => Fintype.card S
local notation "V" => variance k v b
local notation "q" => (v.t+V)
local notation "t" => (b.d/2)

set_option maxHeartbeats 600000 in
theorem payment (hv : Valid v δ) {u K M : ℝ}
    (h : Budget v k b f i z u σ)
    {Z : Ω → Space l} {X Y : Ω → Space m} {U : Ω → Space p}
    {g : A × C → Space l × Space m}
    (hz : Measurable Z) (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hg : Measurable g)
    (hi : Integrable (fun ω => ‖Z ω‖^2) μ)
    (hc : Integrable (fun ω => ‖Y ω - X ω‖^2) μ)
    (hs : μ.map (fun ω => ((Z ω,X ω),U ω)) = simulate σ N g)
    (hK : 0 ≤ K) (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hcost : (∫ ω, ‖Y ω - X ω‖^2 ∂μ) ≤ t*K*v.g*(Comparison.residual v i z+k.θ*f.B))
    (G : Space (Fintype.card ↥(Sᶜ : Finset d.Index)) × B → Space m) (hG : Measurable G)
    {Z' X' : Ξ → Space l} {W T : Ξ → Space m}
    (hZ : Measurable Z') (hX : Measurable X') (hW : Measurable W) (hT : Measurable T)
    (hnew : observation μ Z Y t = observation ρ Z' W t)
    (hold : ρ.map (fun ω => (X' ω,T ω)) = read (received x y k v d j a) ν G (extra v V))
    (hzx : Integrable (fun ω => ‖Z' ω-X' ω‖^2) ρ)
    (hwt : Integrable (fun ω => ‖W ω-T ω‖^2) ρ)
    (herr : (∫ ω, ‖Z' ω-X' ω‖^2 ∂ρ) + (∫ ω, ‖W ω-T ω‖^2 ∂ρ) ≤ M*weakError v f i z)
    (hM : 0 ≤ M) (hweak : 2*(1+k.ε⁻¹)*(1+(b.D+19)/t)*M ≤ k.weak)
    (hj : 0 ≤ z.T)
    (hD : i.D = D x y k v d j a)
    (hmin : i.T = minimum (observation μ Z Y t) q)
    (hel : i.EL = v.g*(1+v.p)*allowance v k f i z) :
    Transport k v f i z ∧ ∃ J : Joined (μ.prod (normal m t))
      (fun w => (Z w.1,Y w.1+w.2)) (U ∘ Prod.fst) q (1+v.p) (allowance v k f i z),
      v.g * (∫ w, ‖Z w.1.1.1-w.2‖^2 + ‖U w.1.1.1-w.1.2‖^2 ∂J.law) ≤ v.g*i.T + i.EL := by
  have ht : 0 < t := half_pos (mul_pos (Real.exp_pos 1) b.η_pos)
  obtain ⟨J⟩ := h.shift μ N hz hx hy hu hg hi hc hs ht hK hfit hcost q
  have hL := (hz.comp (measurable_fst (β := Space m))).prodMk
    ((hy.comp measurable_fst).add measurable_snd)
  obtain ⟨hc₁,_,hc₂⟩ := joint J hL hv.hg.le hmin hel
  have he : 2*(1+k.ε⁻¹)*(1+q/t)*M ≤ k.weak := by
    have := k.ε_pos
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right (uniform k v b hv) ht.le))
      (by positivity)) hM) hweak
  let i' := {i with EL := v.g * (∫ w, ‖U w.1.1.1-w.1.2‖^2 ∂J.law)}
  have hh := transport k v b x y d j a ν (i := i') (z := z) (f := f) hv J G hG hZ hX hW hT
    hnew hold hzx hwt herr he hj hD hc₁ rfl
  exact ⟨⟨hel.le,hh.weak⟩,J,hc₂⟩

end Six.WeakNoise
