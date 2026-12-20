import RenewableSelfRevision.HistoricalFieldClosure.CycleLink

/-! A common measure on any requested energy sublevel, obtained directly for
the constructed transition kernel from a deterministic finite start. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]
variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

variable [Nonempty ι]
theorem component_le (hG : ∀ z, G.read z ≤ 1) (hg : ∀ z, 0 < G.read z)
    {B : ι → ℝ} (hb : ∀ i j, |c i j / (m j).a| ≤ B j)
    {η : ℝ} (he : 0 < η)
    (hη : ∀ (w : ι → Path), w ∈ Noise.good m B → ∀ u ∈ Icc (0:ℝ) 1,
      ∀ y : ι → ℝ, (∀ j, |y j| ≤ B j) → η ≤ G.read ((),y + Noise.z m w u))
    (i j : Fin 6) {y : ι → ℝ} (hy : ∀ k, |y k| ≤ B k) :
    component m B r η (embed j) ≤ P m c G hr 1 (embed i y) := by
  obtain ⟨n,hn,hn'⟩ := reach i j
  refine Measure.le_iff.mpr fun A hA => ?_
  have h := count m c G hr hA hb hG hg he hη n i hy (s:=0) le_rfl (by
    have : (n:ℝ) ≤ 5 := by exact_mod_cast hn
    linarith)
  rw [hn',← mul_assoc] at h
  rw [component,Measure.smul_apply,smul_eq_mul,Measure.map_apply (embed_meas j) hA,
    Measure.restrict_apply (embed_meas j hA)]
  exact (mul_le_mul' (weight_factor m hr he hn B) le_rfl).trans
    (h.trans (include_sector m c G hr hA n i y B))

def box (R : ℝ) (j : ι) := Real.sqrt R + ∑ i, |c i j / (m j).a|

theorem minorize (hG : ∀ z, G.read z ≤ 1) (hg : ∀ z, 0 < G.read z) (R : ℝ) :
    ∃ τ : Measure (E ι), 0 < τ.real univ ∧
      ∀ x, V x ≤ R → τ ≤ P m c G hr 1 x := by
  obtain ⟨η,he,hη⟩ := good_bound m G (box m c R) hg
  have hb (i j) : |c i j / (m j).a| ≤ box m c R j :=
    (Finset.single_le_sum (f:=fun i => |c i j / (m j).a|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  refine ⟨component m (box m c R) r η (embed 0),
    component_positive m (box m c R) r η _ hr he (embed_meas 0),?_⟩
  rintro ⟨i,⟨⟩,y⟩ hy
  refine component_le m c G hr hG hg hb he hη i 0 ?_
  intro j
  have h : y j ^ 2 ≤ R := (Finset.single_le_sum (f:=fun i => y i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans hy
  exact (Real.abs_le_sqrt h).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
