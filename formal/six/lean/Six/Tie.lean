import Six.Shared
import Six.Single
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The two remaining scalar solves on the graph of stationary phase powers.
First solve the price equation with h free. At zero gain this price chooses
the same slope for all h, so the common-rate equation then has a simple zero. -/

noncomputable section
namespace Six
open Real Filter Topology
open scoped ContDiff

variable {n : ℕ∞ω}

namespace Tie

private theorem h0_mem {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : h0 θ ∈ spanH := by
  obtain ⟨hl, hu⟩ := hθ
  have hd : 0 < 2 - θ := by linarith
  have hp : 1 < exp 1 - 1 := by linarith [exp_one_gt_two]
  have hw : 2 * (1 - θ) / (2 - θ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
  have hL := log_pos hp
  constructor
  · exact one_le_exp_iff.mpr (mul_nonneg hw.1 hL.le)
  · exact (le_log_iff_exp_le (by linarith : 0 < exp 1 - 1)).mp
      (mul_le_of_le_one_left hL.le hw.2)

private theorem continuous_h0 {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt h0 θ := by
  have hd : 2 - θ ≠ 0 := by linarith [hθ.2]
  unfold h0
  fun_prop (disch := assumption)

/-- Solve near the compact line segment g = 0 and retain the formula at
zero gain on an open interval about each parameter, including the ends. -/
private theorem solve_line (hn : 1 ≤ n) (hfin : n ≠ ∞) {I : Set ℝ} (hc : IsCompact I) {a : ℝ → ℝ}
    (ha : ∀ x ∈ I, ContinuousAt a x) {F : Plane × ℝ → ℝ}
    (hz : ∀ x ∈ I, ∀ᶠ y in 𝓝 x, F ((0,y), a y) = 0)
    (hF : ∀ x ∈ I, ContDiffAt ℝ n F ((0,x), a x))
    (hd : ∀ x ∈ I, deriv (fun v => F ((0,x), v)) (a x) ≠ 0) :
    ∃ f : Plane → ℝ,
      (∀ x ∈ I, ∀ᶠ u in 𝓝 (mixBase x), ContDiffAt ℝ n f u ∧ F (u, f u) = 0) ∧
      (∀ x ∈ I, ∀ᶠ y in 𝓝 x, f (0,y) = a y) := by
  have hB : Continuous mixBase := continuous_const.prodMk continuous_id
  have hA : ContinuousOn (fun u : Plane => a u.2) (mixBase '' I) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((ha x hx).comp (x := mixBase x) continuousAt_snd).continuousWithinAt
  obtain ⟨f, -, hf, hu⟩ := Implicit.solve (n := n) (F := F) (hfin := hfin)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn)) (hc.image hB) hA
    (by rintro _ ⟨x,hx,rfl⟩; exact (hz x hx).self_of_nhds)
    (by rintro _ ⟨x,hx,rfl⟩; exact hF x hx)
    (by rintro _ ⟨x,hx,rfl⟩; exact hd x hx)
  refine ⟨f, fun x hx => hf _ ⟨x,hx,rfl⟩, ?_⟩
  intro x hx
  have ht := (hB.continuousAt.prodMk_nhds (ha x hx))
  filter_upwards [ht.eventually (hu _ ⟨x,hx,rfl⟩), hz x hx] with y hy hy'
  exact (hy hy').symm

variable {z r s t : Params → ℝ}

private def gap (z r s t : Params → ℝ) (p : Params) : ℝ :=
  WA p.1 p.2.1 p.2.2 (z p) (r p) - WS p.1 p.2.1 p.2.2 (s p) (t p)

private def commonA (z r : Params → ℝ) (p : Params) := JA p.1 (z p) (r p)
private def commonS (s t : Params → ℝ) (p : Params) := JS p.1 (s p) (t p)

private theorem initial (A : Shared z r) (S : Single s t) {h : ℝ} (hh : h ∈ spanH) :
    ∀ᶠ b in 𝓝 h, z (priceBase b) = exp 1 ∧ r (priceBase b) = b / (1-(exp 1)⁻¹)-1 ∧
        s (priceBase b) = exp 1 ∧ t (priceBase b) = exp 1 * (b-1) := by
  have ht : Tendsto (fun b => ((exp 1)⁻¹, b)) (𝓝 h) (𝓝 ((exp 1)⁻¹, h)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (A.initial h hh), ht.eventually (S.initial h hh)]
    with b hb hb'
  refine ⟨hb.1.trans ?_, hb.2, hb'.1.trans ?_, hb'.2.trans ?_⟩ <;>
    simp [div_eq_mul_inv, mul_comm]

private theorem gap_zero (A : Shared z r) (S : Single s t) {h : ℝ} (hh : h ∈ spanH) :
    ∀ᶠ p : Plane in 𝓝 ((exp 1)⁻¹,h), gap z r s t (0,p) = -log p.1 - 1 := by
  have hne : ∀ᶠ p : Plane in 𝓝 ((exp 1)⁻¹,h), p.1 ≠ 0 :=
    continuousAt_fst.eventually_ne (by exact inv_ne_zero (exp_pos 1).ne')
  filter_upwards [A.initial h hh, S.initial h hh, hne] with p ha hs hp
  simp [gap, WA, WS, Z, Zs, ha.1, hs.1, log_inv, mul_inv_cancel₀ hp]
  rw [mul_assoc, mul_inv_cancel₀ hp]
  ring

private theorem common_zero (A : Shared z r) (S : Single s t) {h : ℝ} (hh : h ∈ spanH) :
    ∀ᶠ b in 𝓝 h, commonA z r (priceBase b) = 2 * (log b - log (exp 1 - 1)) ∧
      commonS s t (priceBase b) = log b := by
  have hd : 0 < exp 1 - 1 := by linarith [exp_one_gt_two]
  have hp : 0 < h := lt_of_lt_of_le zero_lt_one hh.1
  filter_upwards [initial A S hh, eventually_gt_nhds hp] with b hb hb'
  obtain ⟨hz, hr, hs, ht⟩ := hb
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  have ha : exp 1 * (1 + (b / (1 - (exp 1)⁻¹) - 1)) / exp 1 ^ 2 = b / (exp 1 - 1) := by
    have hu : 1 - (exp 1)⁻¹ ≠ 0 := by
      rw [show 1 - (exp 1)⁻¹ = (exp 1 - 1) / exp 1 by rw [sub_div, div_self he, one_div]]
      exact div_ne_zero hd.ne' he
    field_simp
    ring
  have hS : (exp 1 + exp 1 * (b - 1)) * exp 1 / (exp 1 * exp 1) = b := by
    field_simp
    ring
  simp only [commonA, commonS, JA, JS, K, Z, Zs, hz, hr, hs, ht]
  rw [show (priceBase b).1 = 0 from rfl]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_add, one_mul, zero_mul,
    ha, hS, log_div hb'.ne' hd.ne', and_self]

private def Smooth (n : ℕ∞ω) (z r s t : Params → ℝ) : Prop :=
  ∀ h ∈ spanH, ∀ᶠ u in 𝓝 (priceBase h),
    ContDiffAt ℝ n z u ∧ ContDiffAt ℝ n r u ∧ ContDiffAt ℝ n s u ∧ ContDiffAt ℝ n t u

private theorem regular_at (A : Shared z r) (S : Single s t) (C : Smooth n z r s t)
    {h : ℝ} (hh : h ∈ spanH) :
    ContDiffAt ℝ n (commonA z r) (priceBase h) ∧
    ContDiffAt ℝ n (commonS s t) (priceBase h) ∧
    ContDiffAt ℝ n (gap z r s t) (priceBase h) := by
  obtain ⟨hz, hr, hs, ht⟩ := (initial A S hh).self_of_nhds
  obtain ⟨cz, cr, cs, ct⟩ := (C h hh).self_of_nhds
  let p := priceBase h
  have hg : p.1 = 0 := rfl
  have hp : 0 < h := lt_of_lt_of_le zero_lt_one hh.1
  have he : 0 < exp 1 := exp_pos 1
  have hu : 0 < 1 - (exp 1)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr zero_lt_one))
  have hK : K p.1 (z p) ≠ 0 := by simp [K, hg, show z p = _ from hz, he.ne']
  have hZ : Z p.1 (z p) (r p) ≠ 0 := by simp [Z, hg, show z p = _ from hz, he.ne']
  have hB : 1 + (1 + p.1) * r p ≠ 0 := by
    rw [hg, hr, add_zero, one_mul, add_sub_cancel]
    exact (div_pos hp hu).ne'
  have hZs : Zs p.1 (s p) (t p) ≠ 0 := by simp [Zs, hg, show s p = _ from hs, he.ne']
  have hD : s p + p.1 ≠ 0 := by rw [hg, hs, add_zero]; exact he.ne'
  have hE : s p + p.1 ^ 2 ≠ 0 := by simp [hg, show s p = _ from hs, he.ne']
  have hT : s p + p.1 + t p ≠ 0 := by
    rw [hg, hs, ht, add_zero, mul_sub, mul_one, add_sub_cancel]
    exact (mul_pos he hp).ne'
  have hN : 1 + p.1 * r p ≠ 0 := by simp [hg]
  have c1 : ContDiffAt ℝ n (fun _ : Params => (1 : ℝ)) p := contDiffAt_const
  have c2 : ContDiffAt ℝ n (fun _ : Params => (2 : ℝ)) p := contDiffAt_const
  have ci : ContDiffAt ℝ n (id : Params → Params) p := contDiffAt_id
  have cg : ContDiffAt ℝ n (fun q : Params => q.1) p := ci.fst
  have cK : ContDiffAt ℝ n (fun q : Params => K q.1 (z q)) p :=
    (cg.pow 2).add ((c1.add cg).mul cz)
  have cZ : ContDiffAt ℝ n (fun q : Params => Z q.1 (z q) (r q)) p :=
    cz.add (cg.mul (c1.add cr))
  have cZs : ContDiffAt ℝ n (fun q : Params => Zs q.1 (s q) (t q)) p :=
    cs.add ((cg.pow 2).mul (c1.add ct))
  have cA : ContDiffAt ℝ n (commonA z r) p := by
    exact c2.mul (((cK.mul (c1.add ((c1.add cg).mul cr))).div (cZ.pow 2)
      (pow_ne_zero 2 hZ)).log (div_ne_zero (mul_ne_zero hK hB) (pow_ne_zero 2 hZ)))
  have cS : ContDiffAt ℝ n (commonS s t) p := by
    exact ((((cs.add cg).add ct).mul (cs.add (cg.pow 2))).div ((cs.add cg).mul cZs)
      (mul_ne_zero hD hZs)).log (div_ne_zero (mul_ne_zero hT hE) (mul_ne_zero hD hZs))
  refine ⟨cA, cS, ?_⟩
  have cL := (cZ.div (c1.add (cg.mul cr)) hN).log (div_ne_zero hZ hN)
  have cgh := cg.mul ci.snd.snd
  exact (((c2.mul cL).add (cgh.mul cA)).sub ((c2.mul ci.snd.fst).mul cz)).sub
    (((cZs.log hZs).add (cgh.mul cS)).sub (ci.snd.fst.mul (cs.add (cg.mul ct))))

private def priceMap (a : Plane → ℝ) (u : Plane) : Params := (u.1, a u, u.2)

private theorem smooth_priceMap {a : Plane → ℝ} {u : Plane} (ha : ContDiffAt ℝ n a u) :
    ContDiffAt ℝ n (priceMap a) u := by
  unfold priceMap
  fun_prop

private theorem solve_price (hn : 1 ≤ n) (hfin : n ≠ ∞)
    (A : Shared z r) (S : Single s t) (C : Smooth n z r s t) :
    ∃ a : Plane → ℝ,
      (∀ h ∈ spanH, ∀ᶠ u in 𝓝 (mixBase h),
        ContDiffAt ℝ n a u ∧ gap z r s t (priceMap a u) = 0) ∧
      (∀ h ∈ spanH, ∀ᶠ b in 𝓝 h, a (0,b) = (exp 1)⁻¹) := by
  let q : Plane × ℝ → Params := fun w => (w.1.1, w.2, w.1.2)
  apply solve_line hn hfin (I := spanH) (a := fun _ => (exp 1)⁻¹)
    (F := gap z r s t ∘ q) isCompact_Icc (fun _ _ => continuousAt_const)
  · intro h hh
    have hu : Tendsto (fun b => ((exp 1)⁻¹, b)) (𝓝 h) (𝓝 ((exp 1)⁻¹, h)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hu.eventually (gap_zero A S hh)] with b hb
    exact hb.trans (by simp [log_inv])
  · intro h hh
    have hq : ContDiffAt ℝ n q ((0,h), (exp 1)⁻¹) := by unfold q; fun_prop
    exact (regular_at A S C hh).2.2.comp (f := q) ((0,h), (exp 1)⁻¹) hq
  · intro h hh
    have hu : Tendsto (fun b => (b, h)) (𝓝 (exp 1)⁻¹) (𝓝 ((exp 1)⁻¹, h)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have he : (fun v => (gap z r s t ∘ q) ((0,h), v)) =ᶠ[𝓝 (exp 1)⁻¹]
        (fun v => -log v - 1) := hu.eventually (gap_zero A S hh)
    have hd := (hasDerivAt_log (inv_ne_zero (exp_pos 1).ne')).neg.sub_const 1
    rw [he.deriv_eq]
    apply hd.deriv.trans_ne
    simp [exp_ne_zero]

private def pick (w : Plane × ℝ) : Plane := (w.1.1, w.2)

private def balance (z r s t : Params → ℝ) (a : Plane → ℝ) (w : Plane × ℝ) : ℝ :=
  (1 - w.1.2) * commonA z r (priceMap a (pick w)) +
    w.1.2 * commonS s t (priceMap a (pick w))

private theorem solve_common (hn : 1 ≤ n) (hfin : n ≠ ∞)
    (A : Shared z r) (S : Single s t) (C : Smooth n z r s t)
    {a : Plane → ℝ}
    (ha : ∀ h ∈ spanH, ContDiffAt ℝ n a (mixBase h))
    (ha₀ : ∀ h ∈ spanH, ∀ᶠ b in 𝓝 h, a (0,b) = (exp 1)⁻¹) :
    ∃ h : Plane → ℝ,
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 (mixBase θ),
        ContDiffAt ℝ n h u ∧ balance z r s t a (u, h u) = 0) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝 θ, h (0,v) = h0 v) := by
  have he (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᶠ b in 𝓝 (h0 θ), ∀ v, balance z r s t a ((0,v),b) =
        (2-v) * log b - 2 * (1-v) * log (exp 1 - 1) := by
    have hb := h0_mem hθ
    filter_upwards [ha₀ _ hb, common_zero A S hb] with b hα hJ v
    have hq : priceMap a (0,b) = priceBase b := by simp [priceMap, priceBase, hα]
    change (1-v) * commonA z r (priceMap a (0,b)) + v * commonS s t (priceMap a (0,b)) = _
    rw [hq, hJ.1, hJ.2]
    ring
  apply solve_line hn hfin (a := h0) (F := balance z r s t a) isCompact_Icc
    (fun _ hθ => continuous_h0 hθ)
  · intro θ hθ
    have hd : θ < 2 := by linarith [hθ.2]
    filter_upwards [(continuous_h0 hθ).eventually (he θ hθ), eventually_lt_nhds hd]
      with v hv hv'
    rw [hv, h0, log_exp, ← mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr hv').ne', sub_self]
  · intro θ hθ
    have hb := h0_mem hθ
    let w : Plane × ℝ := ((0,θ),h0 θ)
    have hq : ContDiffAt ℝ n pick w := by unfold pick; fun_prop
    have hQ : ContDiffAt ℝ n (priceMap a ∘ pick) w :=
      (smooth_priceMap (ha _ hb)).comp w hq
    have heq : (priceMap a ∘ pick) w = priceBase (h0 θ) := by
      simp [priceMap, pick, w, priceBase, (ha₀ _ hb).self_of_nhds]
    obtain ⟨hA, hS, -⟩ := regular_at A S C hb
    rw [← heq] at hA hS
    have hv : ContDiffAt ℝ n (fun p : Plane × ℝ => p.1.2) w := by fun_prop
    exact (((contDiffAt_const (c := (1 : ℝ))).sub hv).mul (hA.comp w hQ)).add
      (hv.mul (hS.comp w hQ))
  · intro θ hθ
    have hd : 0 < 2 - θ := by linarith [hθ.2]
    have hb : 0 < h0 θ := exp_pos _
    have heq : (fun v => balance z r s t a ((0,θ), v)) =ᶠ[𝓝 (h0 θ)]
        (fun v => (2-θ) * log v - 2 * (1-θ) * log (exp 1 - 1)) :=
      (he θ hθ).mono fun _ hv => hv θ
    rw [heq.deriv_eq,
      (((hasDerivAt_log hb.ne').const_mul (2-θ)).sub_const (2 * (1-θ) * log (exp 1 - 1))).deriv]
    exact mul_ne_zero hd.ne' (inv_ne_zero hb.ne')

private def trace (α h : Plane → ℝ) (u : Plane) : Params := (u.1, α u, h u)

private def Regular (n : ℕ∞ω) (α h z r s t : Plane → ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 (mixBase θ),
    ContDiffAt ℝ n α u ∧ ContDiffAt ℝ n h u ∧ ContDiffAt ℝ n z u ∧
    ContDiffAt ℝ n r u ∧ ContDiffAt ℝ n s u ∧ ContDiffAt ℝ n t u

private theorem solve_tie (hn : 1 ≤ n) (hfin : n ≠ ∞)
    (A : Shared z r) (S : Single s t) (C : Smooth n z r s t) :
    ∃ α h : Plane → ℝ,
      Curve α h (z ∘ trace α h) (r ∘ trace α h) (s ∘ trace α h) (t ∘ trace α h) ∧
      Regular n α h (z ∘ trace α h) (r ∘ trace α h) (s ∘ trace α h) (t ∘ trace α h) := by
  obtain ⟨a, ha, ha₀⟩ := solve_price hn hfin A S C
  obtain ⟨h, hh, hh₀⟩ := solve_common hn hfin A S C
    (fun b hb => (ha b hb).self_of_nhds.1) ha₀
  let q : Plane → Plane := fun u => (u.1, h u)
  let α := a ∘ q
  let p := trace α h
  have core (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᶠ u in 𝓝 (mixBase θ), ContDiffAt ℝ n α u ∧ ContDiffAt ℝ n h u ∧
        ContDiffAt ℝ n (z ∘ p) u ∧ ContDiffAt ℝ n (r ∘ p) u ∧
        ContDiffAt ℝ n (s ∘ p) u ∧ ContDiffAt ℝ n (t ∘ p) u ∧
        Tie u.1 u.2 (α u) (h u) (z (p u)) (r (p u)) (s (p u)) (t (p u)) := by
    have hb := h0_mem hθ
    have hq : Tendsto q (𝓝 (mixBase θ)) (𝓝 (mixBase (h0 θ))) := by
      have he : q (mixBase θ) = mixBase (h0 θ) := Prod.ext rfl (hh₀ θ hθ).self_of_nhds
      rw [← he]
      exact continuousAt_fst.prodMk (hh θ hθ).self_of_nhds.1.continuousAt
    have hp : Tendsto p (𝓝 (mixBase θ)) (𝓝 (priceBase (h0 θ))) := by
      have he : priceMap a (mixBase (h0 θ)) = priceBase (h0 θ) :=
        Prod.ext rfl (Prod.ext (ha₀ _ hb).self_of_nhds rfl)
      rw [← he]
      exact (smooth_priceMap (ha _ hb).self_of_nhds.1).continuousAt.tendsto.comp hq
    filter_upwards [hh θ hθ, hq.eventually (ha _ hb), hp.eventually (C _ hb),
      hp.eventually (A.regular _ hb), hp.eventually (S.regular _ hb)]
      with u hu hv hc hA hS
    obtain ⟨cz, cr, cs, ct⟩ := hc
    have cq : ContDiffAt ℝ n q u := (contDiffAt_id.fst).prodMk hu.1
    have cp : ContDiffAt ℝ n p u := (smooth_priceMap hv.1).comp u cq
    exact ⟨hv.1.comp u cq, hu.1, cz.comp u cp, cr.comp u cp, cs.comp u cp, ct.comp u cp,
      ⟨⟨hA.2.2.1, hA.2.2.2, hS.2.2.1, hS.2.2.2⟩, sub_eq_zero.mp hv.2, hu.2⟩⟩
  refine ⟨α, h, ⟨?_, ?_⟩, ?_⟩
  · intro θ hθ
    filter_upwards [core θ hθ] with u hu
    obtain ⟨cα, ch, cz, cr, cs, ct, htie⟩ := hu
    exact ⟨cα.of_le hn, ch.of_le hn, cz.of_le hn, cr.of_le hn, cs.of_le hn, ct.of_le hn, htie⟩
  · intro θ hθ
    have hb := h0_mem hθ
    have hc := continuous_h0 hθ
    filter_upwards [hh₀ θ hθ, hc.eventually (ha₀ _ hb), hc.eventually (initial A S hb)]
      with v hv hv' hinit
    have he : α (0,v) = (exp 1)⁻¹ := by simp [α, q, hv, hv']
    refine ⟨he, hv, ?_⟩
    simp only [Function.comp_apply, trace, he, hv]
    exact hinit
  · intro θ hθ
    filter_upwards [core θ hθ] with u hu
    obtain ⟨cα, ch, cz, cr, cs, ct, -⟩ := hu
    exact ⟨cα, ch, cz, cr, cs, ct⟩

end Tie

open Tie

/-- For any two stationary contact families, the price and common-rate
equations select multipliers on an open neighborhood of the mixing segment. -/
theorem curve_of_contacts {z r s t : Params → ℝ} (A : Shared z r) (S : Single s t) :
    ∃ α h : Plane → ℝ, Curve α h
      (fun u => z (u.1, α u, h u)) (fun u => r (u.1, α u, h u))
      (fun u => s (u.1, α u, h u)) (fun u => t (u.1, α u, h u)) := by
  have hc : Smooth 1 z r s t := by
    intro b hb
    filter_upwards [A.regular b hb, S.regular b hb] with u hu hv
    exact ⟨hu.1, hu.2.1, hv.1, hv.2.1⟩
  obtain ⟨α, h, hh, -⟩ := solve_tie le_rfl (by decide) A S hc
  exact ⟨α, h, hh⟩

/-- The stationary powers and both multipliers can all be chosen analytic,
including at the endpoints of the mixing segment. -/
theorem exists_curve_analytic :
    ∃ α h z r s t, Curve α h z r s t ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 (mixBase θ),
        ContDiffAt ℝ ω α u ∧ ContDiffAt ℝ ω h u ∧ ContDiffAt ℝ ω z u ∧
        ContDiffAt ℝ ω r u ∧ ContDiffAt ℝ ω s u ∧ ContDiffAt ℝ ω t u := by
  obtain ⟨z, r, A, ha⟩ := exists_shared_analytic
  obtain ⟨s, t, S, hs⟩ := exists_single_analytic
  have hc : Smooth ω z r s t := by
    intro b hb
    filter_upwards [ha b hb, hs b hb] with u hu hv
    exact ⟨hu.1, hu.2, hv⟩
  obtain ⟨α, h, he, hr⟩ := solve_tie (by simp) (by decide) A S hc
  exact ⟨α, h, _, _, _, _, he, hr⟩

theorem exists_curve : ∃ α h z r s t, Curve α h z r s t := by
  obtain ⟨α, h, z, r, s, t, he, -⟩ := exists_curve_analytic
  exact ⟨α, h, z, r, s, t, he⟩

end Six
