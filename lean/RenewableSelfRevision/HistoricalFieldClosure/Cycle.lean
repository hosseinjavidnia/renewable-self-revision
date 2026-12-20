import RenewableSelfRevision.HistoricalFieldClosure.Endpoint

/-! Mature six-phase channels and deterministic offsets under a prescribed hold. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]

abbrev E (ι : Type*) := State (Fin 6) Unit ι
abbrev H (ι : Type*) := Lift (ι → Path) (E ι)

def channels {r : ℝ} (hr : 0 < r) : Channels (Fin 6) where
  go x := x+1
  loss := id
  k _ := r
  ω _ := 0
  hk _ := hr.le
  hw _ := le_rfl

variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

abbrev proc := (channels hr).law G (fixed Unit) m c
abbrev L := (proc m c G hr).run
abbrev P := (channels hr).kernel G (fixed Unit) m c

def shift (i : Fin 6) (y : ι → ℝ) (s t : ℝ) (j : ι) :=
  Noise.attenuation (m j) (t-s) * (y j + c i j / (m j).a) - c i j / (m j).a

def point (i : Fin 6) (y : ι → ℝ) (s : ℝ) (w : ι → Path) : H ι :=
  ((s,w),i,(),y + Noise.z m w s)

omit [Fintype ι] in
theorem shift_bound {B : ι → ℝ} (hb : ∀ i j, |c i j / (m j).a| ≤ B j)
    (i : Fin 6) {y : ι → ℝ} (hy : ∀ j, |y j| ≤ B j)
    {s t : ℝ} (ht : s ≤ t) (j : ι) :
    |shift m c i y s t j| ≤ B j := by
  let d := Noise.attenuation (m j) (t-s)
  have hlo : 0 ≤ d := (exp_pos _).le
  have hhi : 0 ≤ 1-d := sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (m j).ha.le) (sub_nonneg.mpr ht)))
  have he : shift m c i y s t j = d * y j - (1-d)*(c i j / (m j).a) := by
    unfold shift d; ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hlo,abs_of_nonneg hhi]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hy j) hlo)
    (mul_le_mul_of_nonneg_left (hb i j) hhi)).trans_eq (by ring)

theorem advance (i : Fin 6) (y : ι → ℝ) (s t : ℝ) (w : ι → Path) :
    (L m c G hr).advance (point m i y s w) t =
    point m i (shift m c i y s t) t w := by
  change ((t,w),i,(),fun j => Noise.move (m j) (c i j) (w j) s t
    (y j + Noise.z m w s j)) = _
  unfold point
  congr 3
  ext j
  simp [Noise.move,shift,Noise.z]
  ring

theorem jump (i : Fin 6) (y : ι → ℝ) (s : ℝ) (w : ι → Path)
    (hG : ∀ z, 0 < G.read z) {f : H ι → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(L m c G hr).mark (point m i y s w)) =
      f (point m (i+1) y s w) := by
  let M := (channels hr).marks G
  let x : E ι := (i,(),y + Noise.z m w s)
  have he : M.ratio x = 1 := by
    change r * G.read x.2 / (r * G.read x.2 + 0) = 1
    rw [add_zero,div_self (mul_pos hr (hG _)).ne']
  refine Eq.trans ((proc m c G hr).mark_test w s x hf) ?_
  refine Eq.trans (M.mark_test x
    (show Measurable (fun z => f ((s,w),z)) from hf.comp (measurable_const.prodMk measurable_id))) ?_
  rw [he,sub_self,ENNReal.ofReal_one,ENNReal.ofReal_zero,zero_mul,add_zero,one_mul]
  rfl

theorem hazard (i : Fin 6) (y : ι → ℝ) (s : ℝ) (w : ι → Path) :
    (L m c G hr).rate (point m i y s w) = r * G.read ((),y+Noise.z m w s) :=
  add_zero _

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
