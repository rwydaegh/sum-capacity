import Letters.SenderChannel

/-! One block of the random coding experiment. A receiver tests the
candidate pair of its own sender and the common label of the other sender
against the observed vector. The actual input indices generate that vector.
The two Boolean flags indicate which common indices are correct. -/

noncomputable section

namespace Letters.Packing

open MeasureTheory ProbabilityTheory Channel Entropy

variable {n : ℕ} (u v : Sender n)

abbrev Sample := ((u.W × u.I) × v.W) × Space n

/-- The first coordinate is the candidate pair. When the common index is
right but the private one is wrong, the actual input is a second draw at
the same label. With a wrong common index it has the marginal input law. -/
def own (s : Bool) : Law ((u.W × u.I) × u.I) where
  prob z := u.joint.prob z.1 * (u.selected s z.1.1).prob z.2
  nonneg z := mul_nonneg (u.joint.nonneg _) ((u.selected _ _).nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, Law.total]

/-- The other sender contributes just a candidate common label. -/
def other (t : Bool) : Law (v.W × v.I) where
  prob z := v.r.prob z.1 * (v.selected t z.1).prob z.2
  nonneg z := mul_nonneg (v.r.nonneg _) ((v.selected _ _).nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, Law.total]

def numerator (a : ℝ) (p : Sample u v) :=
  Entropy.pdf (v.q p.1.2) (a • v.X) (p.2 - u.X p.1.1.2)

def denominator (a : ℝ) (s t : Bool) (p : Sample u v) :=
  Entropy.pdf (ShiftLaw.mix (u.selected s p.1.1.1) (v.selected t p.1.2))
    (fun ij => u.X ij.1 + a • v.X ij.2) p.2

def transmit (a : ℝ) (z : ((u.W × u.I) × (v.W × v.I)) × Space n) : Sample u v :=
  ((z.1.1,z.1.2.1), u.X z.1.1.2 + a • v.X z.1.2.2 + z.2)

def compete (a : ℝ) (z : (((u.W × u.I) × u.I) × (v.W × v.I)) × Space n) : Sample u v :=
  ((z.1.1.1,z.1.2.1), u.X z.1.1.2 + a • v.X z.1.2.2 + z.2)

theorem measurable_transmit (a : ℝ) : Measurable (transmit u v a) :=
  (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk
    ((((measurable_of_finite u.X).comp measurable_fst.fst.snd).add
      (((measurable_of_finite v.X).comp measurable_fst.snd.snd).const_smul a)).add measurable_snd)

theorem measurable_compete (a : ℝ) : Measurable (compete u v a) :=
  (measurable_fst.fst.fst.prodMk measurable_fst.snd.fst).prodMk
    ((((measurable_of_finite u.X).comp measurable_fst.fst.snd).add
      (((measurable_of_finite v.X).comp measurable_fst.snd.snd).const_smul a)).add measurable_snd)

def truth (a : ℝ) : Measure (Sample u v) :=
  ((u.joint.dist.prod v.joint.dist).prod (stdGaussian (Space n))).map (transmit u v a)

def wrong (a : ℝ) (s t : Bool) : Measure (Sample u v) :=
  (((own u s).dist.prod (other v t).dist).prod (stdGaussian (Space n))).map (compete u v a)

instance truth_probability (a : ℝ) : IsProbabilityMeasure (truth u v a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_transmit u v a).aemeasurable).mpr inferInstance

instance wrong_probability (a : ℝ) (s t : Bool) : IsProbabilityMeasure (wrong u v a s t) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_compete u v a).aemeasurable).mpr inferInstance

section Trees

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Lift the true entries of two independent trees to one channel trial. -/
theorem truth_law (a : ℝ) {f : A → u.W × u.I} {g : B → v.W × v.I}
    (hf : MeasurePreserving f μ u.joint.dist) (hg : MeasurePreserving g ν v.joint.dist) :
    MeasurePreserving (fun z : (A × B) × Space n =>
      ((f z.1.1, (g z.1.2).1), u.X (f z.1.1).2 + a • v.X (g z.1.2).2 + z.2))
      ((μ.prod ν).prod (stdGaussian (Space n))) (truth u v a) :=
  ((measurable_transmit u v a).measurePreserving _).comp
    ((hf.prod hg).prod (MeasurePreserving.id _))

/-- The selected entries need only have the specified pair laws. No
further independence among the entries of either tree is required. -/
theorem wrong_law (a : ℝ) (s t : Bool) {f : A → (u.W × u.I) × u.I} {g : B → v.W × v.I}
    (hf : MeasurePreserving f μ (own u s).dist) (hg : MeasurePreserving g ν (other v t).dist) :
    MeasurePreserving (fun z : (A × B) × Space n =>
      (((f z.1.1).1, (g z.1.2).1), u.X (f z.1.1).2 + a • v.X (g z.1.2).2 + z.2))
      ((μ.prod ν).prod (stdGaussian (Space n))) (wrong u v a s t) :=
  ((measurable_compete u v a).measurePreserving _).comp
    ((hf.prod hg).prod (MeasurePreserving.id _))

end Trees

end Letters.Packing
