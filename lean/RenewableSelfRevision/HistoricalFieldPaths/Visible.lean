import RenewableSelfRevision.HistoricalFieldPaths.Fibers

/-! The raw profile evolves independently of its decomposition into background
and modes. This holds even with linearly dependent eigenfunctions. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Visible
open HistoricalFieldAudit
variable {K I ι : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
    (P : Heat K) (β : ℝ) (g : Profile K) (m : ι → Mode) (φ : ι → Profile K)

abbrev E (I K ι : Type*) [TopologicalSpace K] := State I (Profile K) ι
abbrev V (I K : Type*) [TopologicalSpace K] := I × Profile K

def see (x : E I K ι) : V I K := (x.1,x.2.1 + ∑ j, x.2.2 j • φ j)
def choose (ι : Type*) (x : V I K) : E I K ι := (x.1,x.2,0)

omit [CompactSpace K] in
theorem inverse (x : V I K) : see φ (choose ι x) = x := by simp [see,choose]

theorem see_cont [TopologicalSpace I] : Continuous (see (I:=I) φ) := by
  unfold see
  fun_prop

omit [CompactSpace K] [Fintype ι] in
theorem choose_cont [TopologicalSpace I] : Continuous (choose (I:=I) (K:=K) ι) :=
  continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

variable (h : ∀ j, P.Generator (φ j) ((-((m j).a-β)) • φ j))
include h

omit [Fintype ι] in
theorem damping (j : ι) {t : ℝ} (ht : 0 ≤ t) :
    P.damp β t (φ j) = Noise.attenuation (m j) t • φ j := by
  rw [Heat.damp,ContinuousLinearMap.smul_apply,P.eigen (h j) ht,smul_smul,← exp_add,
    Noise.attenuation]
  congr 2
  ring

theorem update (c : I → ι → ℝ) (w : ι → Path) {s t : ℝ} (ht : s ≤ t)
    (x : E I K ι) :
    see φ (Field.move (P.background β g) m c w s t x) =
      (x.1,P.flow β g (t-s) (see φ x).2 +
        ∑ j, Noise.move (m j) (c x.1 j) (w j) s t 0 • φ j) := by
  simp only [see,Field.move,Heat.background,max_eq_left (sub_nonneg.mpr ht),Heat.flow,
    map_add,map_sum,map_smul,damping P β m φ h _ (sub_nonneg.mpr ht),smul_smul]
  have e (j) : Noise.move (m j) (c x.1 j) (w j) s t (x.2.2 j) =
      x.2.2 j * Noise.attenuation (m j) (t-s) + Noise.move (m j) (c x.1 j) (w j) s t 0 := by
    unfold Noise.move
    ring
  simp_rw [e,add_smul,Finset.sum_add_distrib]
  congr 1
  abel

theorem preserve (c : I → ι → ℝ) (w : ι → Path) {s t : ℝ} (ht : s ≤ t)
    (x y : E I K ι) (he : see φ x = see φ y) :
    see φ (Field.move (P.background β g) m c w s t x) =
      see φ (Field.move (P.background β g) m c w s t y) := by
  have hp : x.1 = y.1 := (congrArg Prod.fst he : (see φ x).1 = (see φ y).1)
  rw [update P β g m φ h c w ht x,update P β g m φ h c w ht y,he,hp]

end Visible

end RenewableSelfRevision.HistoricalFieldPaths
