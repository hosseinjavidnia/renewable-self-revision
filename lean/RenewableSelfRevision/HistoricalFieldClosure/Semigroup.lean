import RenewableSelfRevision.HistoricalFieldClosure.Cuts

/-! Chapman–Kolmogorov for the conditional law on the full lifted state. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Interlace
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

theorem total_recursion (t : ℝ) (x : H) :
    L.total t x = L.silent t x + (L.total t ∘ₖ L.first t) x := by
  ext A hA
  rw [Measure.add_apply,Kernel.comp_apply' _ _ _ hA,L.renew t x hA]

theorem rec_test (s : ℝ) (x : H) {f : H → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂L.total s x) = L.W x s * f (L.advance x s) +
      ∫⁻ y, (∫⁻ z, f z ∂L.total s y) ∂L.first s x := by
  rw [L.total_recursion s x,lintegral_add_measure,L.silent_test s x hf,
    Kernel.lintegral_comp _ _ _ hf]

theorem rec_cut {x : H} {s t : ℝ} (hs : L.now x ≤ s) (ht : s ≤ t)
    {A : Set H} (hA : MeasurableSet A) :
    L.total t x A = L.W x s * L.total t (L.advance x s) A +
      ∫⁻ y, L.total t y A ∂L.first s x := by
  rw [L.renew t x hA,L.silent_cut hs ht hA,L.first_cut hs ht ((L.total t).measurable_coe hA),
    L.renew t (L.advance x s) hA,mul_add,add_comm (∫⁻ y, L.total t y A ∂L.first s x),
    add_assoc]

theorem minimal {s : ℝ} {f g b : H → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hf1 : ∀ x, f x ≤ 1)
    (fr : ∀ x, L.now x ≤ s → f x = b x + ∫⁻ y, f y ∂L.first s x)
    (gr : ∀ x, L.now x ≤ s → g x = b x + ∫⁻ y, g y ∂L.first s x)
    (x : H) (hx : L.now x ≤ s) : f x ≤ g x := by
  have he (n : ℕ) (z : H) (hz : L.now z ≤ s) :
      f z ≤ g z + L.iter s n z univ := by
    induction n generalizing z with
    | zero => simpa [iter] using (hf1 z).trans (show 1 ≤ g z + 1 from le_add_self)
    | succ n ih =>
      rw [fr z hz,gr z hz,iter,Kernel.comp_apply' _ _ _ MeasurableSet.univ,add_assoc,
        ← lintegral_add_left hg]
      exact add_le_add le_rfl (L.first_dominated s z hf
        (hg.add ((L.iter s n).measurable_coe MeasurableSet.univ)) fun y hy => ih y hy.2)
  have ht := (tendsto_const_nhds (x:=g x)).add (L.no_explosion s x)
  rw [add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun n => he n x hx)

theorem cut {x : H} {s t : ℝ} (hs : L.now x ≤ s) (ht : s ≤ t) :
    L.total t x = (L.total t ∘ₖ L.total s) x := by
  ext A hA
  let f (z : H) := L.total t z A
  let g (z : H) := (L.total t ∘ₖ L.total s) z A
  let b (z : H) := L.W z s * f (L.advance z s)
  have hf : Measurable f := (L.total t).measurable_coe hA
  have hg : Measurable g := (L.total t ∘ₖ L.total s).measurable_coe hA
  have hf1 (z : H) : f z ≤ 1 := prob_le_one
  have hg1 (z : H) : g z ≤ 1 := prob_le_one
  have fr (z : H) (hz : L.now z ≤ s) : f z = b z + ∫⁻ y, f y ∂L.first s z :=
    L.rec_cut hz ht hA
  have gr (z : H) (_hz : L.now z ≤ s) : g z = b z + ∫⁻ y, g y ∂L.first s z := by
    simp only [g,Kernel.comp_apply' _ _ _ hA]
    exact L.rec_test s z hf
  exact le_antisymm (L.minimal hf hg hf1 fr gr x hs) (L.minimal hg hf hg1 gr fr x hs)

theorem total_start (x : H) : L.total (L.now x) x = Measure.dirac x := by
  ext A hA
  rw [L.renew _ x hA,L.silent_event x _ hA,L.start,Measure.dirac_apply' _ hA,
    L.first_test _ _ ((L.total (L.now x)).measurable_coe hA)]
  simp [W,R]
  rfl

end RenewableSelfRevision.HistoricalFieldClosure.Interlace
