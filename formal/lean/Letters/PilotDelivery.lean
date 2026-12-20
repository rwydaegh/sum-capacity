import Letters.PilotComparison
import Letters.PilotVariance
import Letters.PilotMatch

/-! A matched pair uses the same two input laws at both receivers. -/
noncomputable section
namespace Letters.Pilot
open MeasureTheory Channel Real
variable {n d : ℕ} {t ε P Q : ℝ}

theorem controlled (x y : Parts n) (hn : 0 < n) : Controlled x y := by
  intro u v z r s hr hrs
  exact H_variance hn (labels_meas x y u v) (signal_meas x y z) (signal_int x y z) hr hrs

theorem reduced_power (ht : 0 ≤ t) (hP : 0 ≤ P) {p : ℝ} (hp : p ≤ 1 + 4*t) :
    (reduce t (√P))^2 * p ≤ P := by
  have ha : 0 < 1+4*t := by positivity
  rw [reduce, mul_pow, inv_pow, sq_sqrt ha.le, sq_sqrt hP, mul_assoc, ← div_eq_inv_mul,
    div_le_iff₀ ha]
  exact mul_le_mul_of_nonneg_left hp hP

theorem after_scaling (x y : Parts n) (hn : 0 < n) (ht : 0 ≤ t)
    (a b c d l m : ℝ) (X Y : Input n)
    (h : ∀ u v, row a X Y u v =
        (test (reduce t c) (a * reduce t d) l m u v).eval (profile t x y)) :
    ((tests c (a*d) l m).eval (profile t x y)).Erodes
      (Approximation.first (rows a b X Y)) (log (1+4*t)) := by
  have he : a * reduce t d = reduce t (a*d) := by unfold reduce; ring
  have ht' := reduced_tests x y (controlled x y hn) ht c (a*d) l m
  rw [← he] at ht'
  simp only [Approximation.first, rows, h]
  exact ht'

/-- The achieved pair itself belongs to one letter, without closure or
a time-sharing variable. -/
def oneLetter (a b P Q : ℝ) (d : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ X Y : Input d, X.power ≤ P ∧ Y.power ≤ Q ∧
    ∃ r : Rates, (rows a b X Y).Allows r ∧ r.pair = z}

theorem oneLetter_subset (a b P Q : ℝ) (hd : 0 < d) :
    oneLetter a b P Q d ⊆ Averaging.region (laws a b d) P Q := by
  rintro z ⟨X,Y,hX,hY,r,hr,he⟩
  refine ⟨single a b X Y, single_mem a b X Y hd le_rfl, ?_, r, ?_, he⟩
  · exact (single_feasible a b X Y).mpr ⟨hX,hY⟩
  · rwa [single_average]

theorem use_match {v w : Tuple t} {T₁ T₂ : Uniform.Tests} {R₁ R₂ r₁ r₂ K₁ K₂ : ℝ}
    (ht : 0 ≤ t) (hε : 10*t ≤ ε) (hd : 0 < d) (hdiv : w.n ∣ d) (hm : Matched v w)
    (h₁ : Uniform.Original T₁ (profile t v.x v.y) R₁ r₁ K₁ K₂ t)
    (h₂ : Uniform.Original T₂ (profile t v.y v.x) R₂ r₂ K₂ K₁ t)
    (a b : ℝ) (X Y : Input w.n) (hX : X.power ≤ P) (hY : Y.power ≤ Q)
    (hs : (T₁.eval (profile t w.x w.y)).Erodes
      (Approximation.first (rows a b X Y)) (log (1+4*t)))
    (hs' : (T₂.eval (profile t w.y w.x)).Erodes
      (Approximation.first (rows b a Y X)) (log (1+4*t))) :
    (max (R₁-ε) 0, max (R₂-ε) 0) ∈ oneLetter a b P Q d := by
  obtain ⟨r,hr,he⟩ := deliver (y := rows a b X Y) ht hε hm h₁ h₂ hs hs'
    ⟨row_nonneg _ _ _ _ _,row_nonneg _ _ _ _ _,row_nonneg _ _ _ _ _,row_nonneg _ _ _ _ _⟩
    ⟨row_nonneg _ _ _ _ _,row_nonneg _ _ _ _ _,row_nonneg _ _ _ _ _,row_nonneg _ _ _ _ _⟩
  obtain ⟨X',Y',hx,hy,hr'⟩ := repeat_pair w.hn hd hdiv X Y
  exact ⟨X',Y',hx.trans_le hX,hy.trans_le hY,r,by rwa [hr'],he⟩

end Letters.Pilot
