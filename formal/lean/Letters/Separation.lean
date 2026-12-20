import Letters.Averaging
import Letters.Comparison
import Letters.Construction

/-! Conditional separation for families of integrable information rows.
The two inputs below specify the remaining estimates on actual channel laws.
Neither an arbitrary real function H nor the desired separation is a premise. -/
noncomputable section

namespace Letters.Separation
open MeasureTheory Filter Averaging Comparison Price

abbrev Family := ℕ → Set Scheme.{0}

def value (laws : Family) : Region := fun d => H (laws d)

def η (k : ℕ) : ℝ := ((k : ℝ)^3)⁻¹
def β (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) - 1)
def U (g : ℝ) (k n : ℕ) : ℝ := ref g (P k n) (Q k n)

def sums (laws : Set Scheme.{0}) (p q : ℝ) : Set ℝ :=
  (fun z : ℝ × ℝ => z.1 + z.2) '' closure (region laws p q)

/-- In an actual channel the three component laws must produce these rows.
The averaged law is required to meet both budgets, at the same powers as
the short letters. -/
def ListInputs (laws : Family) (g : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ d : ℕ → Construction.Data,
    Construction.Inputs d (g⁻¹ - g) (L g) (A g) (m₀ g) (β k) ∧
    ∀ᶠ n : ℕ in atTop, (d n).N * (d n).Q = P k n ∧ (d n).U = U g k n ∧
      BddAbove (sums (laws n) (P k n) (Q k n)) ∧
      ∃ s ∈ laws n, Feasible s (P k n) (Q k n) ∧ average s = (d n).rows

/-- A state's errors are measured before dividing the objective by Q.
A state already below the cutoff requires no analytic estimates. -/
def StateInputs (g e P Q Λ E : ℝ) (r : Rows) : Prop :=
  F g e Q r.S r.T r.D ≤ Λ - 5*C g/P ∨
  ∃ e₁ e₂ Δ l₁ l₂ b εp εt εc : ℝ,
    0 ≤ e₁ ∧ 0 ≤ e₂ ∧ r.S + r.T = Λ - e₁ - e₂ - Δ ∧
    A g * (l₁ + l₂) - εp ≤ Q * Δ ∧
    (g⁻¹ - g) * (Q/P) - 2*L g*b - εt ≤ r.T - r.S ∧
    r.D - r.S ≤ g*(1+e)*(l₁+l₂) - (1+L g)*b - g*(Q/P) + εc ∧
    εp - γ g e * εt + m g e * εc ≤ E * (Q/P)

def ShortInputs (laws : Family) (g : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 0 < j → 128*j ≤ k →
    ∀ E : ℝ, 0 < E → ∀ᶠ n : ℕ in atTop,
      (region (laws j) (P k n) (Q k n)).Nonempty ∧
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        ∀ s ∈ laws j, Feasible s (P k n) (Q k n) →
          ∀ᵐ h ∂s.μ, StateInputs g (η k) (P k n) (Q k n)
            (4 * U g k n + a * (s.p h - P k n) + b * (s.q h - Q k n)) E (s.x h)

variable {laws : Family} {g : ℝ}

theorem lower_rate (hl : ListInputs laws g) : LongEstimate (value laws) g := by
  filter_upwards [hl] with k hk
  obtain ⟨d,h,hr⟩ := hk
  have ha : ∀ᶠ n in atTop, ∀ r : Rates, (d n).rows.Allows r →
      r.sum ≤ value laws n (P k n) (Q k n) := by
    filter_upwards [hr] with n hn
    obtain ⟨_,_,hb,s,hs,hp,hs'⟩ := hn
    intro r h₁
    apply le_csSup hb
    refine ⟨r.pair, subset_closure ?_, r.pair_sum⟩
    exact ⟨s,hs,hp,r,hs'.symm ▸ h₁,rfl⟩
  intro ε he
  filter_upwards [hr, Construction.upper_bound h _ ha ε he] with n hn hlower
  rw [hn.1, hn.2.1] at hlower
  have heq : A g/4 + (g⁻¹-g)/(8*L g)*m₀ g*(1+L g*β k) =
      C g - α g*m₀ g*L g/((k : ℝ)-1) := by unfold C α β; ring
  rw [heq] at hlower
  exact hlower

theorem pointwise {e p q Λ E : ℝ} {r : Rows}
    (hg : 0 < g) (hg1 : g < 1) (he : 0 ≤ e) (hp : 0 < p) (hq : 0 < q)
    (hE : 0 ≤ E) (h : StateInputs g e p q Λ E r) :
    F g e q r.S r.T r.D ≤ Λ - (4*C g/(1+e) - E)/p := by
  rcases h with hf | ⟨e₁,e₂,Δ,l₁,l₂,b,εp,εt,εc,he₁,he₂,h₁,h₂,h₃,h₄,h₅⟩
  · have hc := C_pos hg hg1
    have hu : 4*C g/(1+e) ≤ 4*C g := by
      exact div_le_self (by positivity) (by linarith)
    exact hf.trans (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hp.le) Λ)
  · exact unscale hq (certificate hg hg1 he hq he₁ he₂ h₁ h₂ h₃ h₄) h₅

theorem upper_rate (hg : 0 < g) (hg1 : g < 1) (hs : ShortInputs laws g) :
    ShortEstimate (value laws) g := by
  filter_upwards [hs, eventually_ge_atTop 2] with k hk hk2
  intro j hj hjk ε hε
  have hq : Tendsto (Q k) atTop atTop := by
    exact (tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : 0 ≤ η k := by unfold η; positivity
  filter_upwards [hk j hj hjk (4*ε) (by positivity),
    hq.eventually (eventually_gt_atTop (|γ g (η k)| + m g (η k))),
    eventually_gt_atTop 0] with n h hn hn0
  obtain ⟨hne,a,b,ha,hb,hst⟩ := h
  have hp : 0 < P k n := by unfold P; positivity
  have hq' : 0 < Q k n := by unfold Q; positivity
  have hbound : H (laws j) (P k n) (Q k n) ≤ U g k n -
      ((4*C g/(1+η k) - 4*ε)/P k n)/4 := by
    apply H_le hg hg1 he hn ha hb _ hne
    intro s hmem hfeas
    filter_upwards [hst s hmem hfeas] with w hw
    exact pointwise hg hg1 he hp hq' (by positivity) hw
  change C g/(1 + η k) - ε ≤ P k n * (U g k n - H (laws j) (P k n) (Q k n))
  have hu := mul_le_mul_of_nonneg_left hbound hp.le
  rw [mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ hp.ne'] at hu
  rw [mul_div_assoc 4 (C g)] at hu
  linarith only [hu]

/-- The order of quantifiers is the one in Theorem 1. This implication is
conditional on the construction and short-letter estimates for the same laws. -/
theorem conditional_gap (hg : 0 < g) (hg1 : g < 1)
    (hl : ListInputs laws g) (hs : ShortInputs laws g) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 0 < j → 128*j ≤ k →
      lower (fun n => P k n *
        (value laws n (P k n) (Q k n) - value laws j (P k n) (Q k n))) (gain g / k) :=
  quantitative hg hg1 (lower_rate hl) (upper_rate hg hg1 hs)

theorem conditional_strict (hg : 0 < g) (hg1 : g < 1)
    (hl : ListInputs laws g) (hs : ShortInputs laws g) (d : ℕ) (hd : 0 < d) :
    ∃ k : ℕ, 128*d ≤ k ∧ ∀ᶠ n in atTop, d < n ∧
      value laws d (P k n) (Q k n) < value laws n (P k n) (Q k n) :=
  no_fixed_limit hg hg1 (lower_rate hl) (upper_rate hg hg1 hs) d hd

end Letters.Separation
