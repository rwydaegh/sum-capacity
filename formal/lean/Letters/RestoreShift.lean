import Letters.WideNoise
import Letters.ChangeRows
import Letters.RestoreCost
import Letters.AtomCost

/-! Restore the original shifts with one enlarged reference density.
The threshold for the output test is independent of the noise mixture. -/
noncomputable section
namespace Letters.ShiftLaw
open Real MeasureTheory Entropy Filter
open scoped Classical
variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem restore (p : Law ι) (x v : ι → F) (L : F →L[ℝ] E) (q : Law κ) (z : κ → E)
    {P : ℝ} (hP : 2 ≤ P) (hL : ‖L‖ ≤ P)
    (hc : ∑ i, p.prob i * (if v i ≠ x i then 1 + ‖x i‖^2 else 0) ≤ P ^ (-0.48 : ℝ)) :
    info p q z (L ∘ x) 1 ≤ info p q z (L ∘ v) 1 +
      P ^ (-0.48 : ℝ) * (2 + ((Module.finrank ℝ E:ℝ)+1)*log P) := by
  obtain ⟨g,hg,hgi,hgm,hdom⟩ := wide_noise q z hP
  let r := row q z (L ∘ x) 1
  let s := row q z (L ∘ v) 1
  let a := fun i => (Module.finrank ℝ E:ℝ) * log P + ‖L (x i)‖^2 / P^2
  obtain ⟨hr,her⟩ := kl_integral p q z (L ∘ x) 1 (avg_eq_pdf _ _ _ _ _)
  obtain ⟨hs,hes⟩ := kl_integral p q z (L ∘ v) 1 (avg_eq_pdf _ _ _ _ _)
  have he (i : ι) (hi : ¬ v i ≠ x i) : r i = s i := by
    funext y
    simp only [r,s,row,Function.comp_apply,not_not.mp hi]
  have hw (i : ι) (_ : v i ≠ x i) (y : E) : log (r i y) ≤ log (g y) + a i := by
    simpa only [r,row,Function.comp_apply,one_smul,a,add_assoc] using hdom (L (x i)) y
  have hm (t : ι → E) (i : ι) : (∫ y, row q z t 1 i y) = 1 :=
    (integral_sub_right_eq_self (Entropy.pdf q z) ((1:ℝ) • t i)).trans (integral_pdf _ _)
  have hpos : 0 < 1 / P := one_div_pos.mpr (by linarith)
  have hh := change_rows p r s (fun i => v i ≠ x i) g a hpos hg hgi hgm
    (fun _ _ => pdf_pos _ _ _) (fun _ _ => pdf_pos _ _ _)
    (fun _ => (integrable_pdf q z).comp_sub_right _) (fun _ => (integrable_pdf q z).comp_sub_right _)
    (hm _) (hm _) hr hs he hw
  rw [← her,← hes]
  rw [add_assoc] at hh
  exact hh.trans (add_le_add le_rfl (rare_cost p x v L hP hL _ hc))

variable [FiniteDimensional ℝ F]

theorem raw_bound (p : Law ι) (x v : ι → F) (L : F →L[ℝ] E) (q : Law κ) (z : κ → E)
    {P : ℝ} {k K : ℕ} (hK : 4194304 ≤ K) (hk : K ≤ 4*k) (hP : 2 ≤ P) (hL : ‖L‖ ≤ P)
    (hr : 2 * (P ^ (-0.48 : ℝ) * (2 + ((Module.finrank ℝ E:ℝ)+1)*log P)) ≤ P ^ (-0.15 : ℝ))
    (hc : ∑ i, p.prob i * (if v i ≠ x i then 1 + ‖x i‖^2 else 0) ≤ P ^ (-0.48 : ℝ))
    (h : WeakSignal.Estimates k p.prob v) :
    2 * info p q z (L ∘ x) 1 ≤ (1+1/(K:ℝ)^3)*(‖L‖^2 * fisher q z) + P ^ (-0.15 : ℝ) := by
  have hu := clipped p v L q z hK hk h
  have hh := restore p x v L q z hP hL hc
  change 2 * info p q z (L ∘ v) 1 ≤ _ at hu
  linarith only [hu,hh,hr]


open Comparison ClippedChannel

/-- The state and both alphabets may vary with the power. The quantifiers
over the shift and the mixture come after the threshold. In whitened
coordinates, a projected shift with noise variance at least P⁻² has
operator norm at most P. -/
theorem from_outputs {T Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [BorelSpace F]
    {l : Filter T} {a b : ℝ} {K : ℕ}
    (D : T → State F Ω K a b)
    (hK : 4194304 ≤ K) (hd : 128*Module.finrank ℝ F ≤ K)
    (hg : 1/4 ≤ a^2) (ha : a^2 < 1) (hb : b^2 < 1)
    (hn : Tendsto (fun t => ((D t).n:ℝ)) l atTop)
    {σ : T → ℝ} (hs : ∀ t, |σ t| = 1)
    {α : T → Type*} [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, MeasurableSingletonClass (α t)]
    (I : ∀ t, Ω → α t) (B : ∀ t, α t → F)
    (mI : ∀ t, Measurable (I t))
    (hB : ∀ t, ∀ᵐ ω ∂(D t).law, (D t).B ω = B t (I t ω)) :
    ∀ᶠ t in l, ∀ (L : F →L[ℝ] E), ‖L‖ ≤ P K (D t).n →
      ∀ (β : Type*) [Fintype β] (q : Law β) (z : β → E),
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        2 * info p q z (fun i => L ((σ t / √(Q K (D t).n)) • B t i)) 1 ≤
          (1+1/(K:ℝ)^3)*(‖L‖^2 * fisher q z) + P K (D t).n ^ (-0.15 : ℝ) := by
  have hh := State.inside_from_outputs D (by omega) hd hg ha hb hn hs I B mI hB
  have hp : Tendsto (fun t => P K (D t).n) l atTop :=
    (tendsto_pow_atTop (by omega : K ≠ 0)).comp hn
  filter_upwards [hh,hp.eventually (eventually_ge_atTop 2),
    hp.eventually (error_rate (Module.finrank ℝ E))] with t ht he hr
  intro L hL β _ q z
  let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
    fun _ => measureReal_nonneg,by simp⟩
  have hc := (D t).finite_cost (hs t) (by omega) (by omega) hg ha (I t) (B t) (mI t) (hB t)
  have hu := raw_bound p (fun i => (D t).original (σ t) (B t i))
    (fun i => (D t).atom (σ t) (B t i)) L q z hK (k := 2*((K+7)/8)) (by omega)
      he hL hr hc ht
  simp only [Function.comp_def,(D t).original_eq (by omega : 0 < K)] at hu
  exact hu

end Letters.ShiftLaw
