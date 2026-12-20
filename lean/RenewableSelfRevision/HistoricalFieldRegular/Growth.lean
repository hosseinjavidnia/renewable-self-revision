import RenewableSelfRevision.HistoricalFieldForward.All
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [TopologicalSpace X]
abbrev Form (X ι : Type*) := X × (ι → ℝ) → ℝ

def size (y : ι → ℝ) := ∑ j, y j ^ 2
def Grows (f : Form X ι) (k : ℝ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ z, |f z| ≤ C * exp (k * size z.2)
structure Fast (f : Form X ι) : Prop where
  cont : Continuous f
  dec : ∃ k : ℝ, 0 < k ∧ Grows f (-k)
structure Slow (f : Form X ι) : Prop where
  cont : Continuous f
  inc : ∀ k : ℝ, 0 < k → Grows f k

variable {f g : Form X ι} {u v : ℝ}
omit [TopologicalSpace X] in
theorem Grows.mono (h : Grows f u) (he : u ≤ v) : Grows f v := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun z => (h z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)⟩
  exact mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [TopologicalSpace X] in
theorem Grows.add (h : Grows f u) (l : Grows g u) : Grows (f+g) u := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,l⟩ := l
  exact ⟨C+D,add_nonneg hC hD,fun z => by
    rw [add_mul]; exact (abs_add_le ..).trans (add_le_add (h z) (l z))⟩

omit [TopologicalSpace X] in
theorem Grows.mul (h : Grows f u) (l : Grows g v) : Grows (f*g) (u+v) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,l⟩ := l
  exact ⟨C*D,mul_nonneg hC hD,fun z => by
    rw [Pi.mul_apply,abs_mul,add_mul,exp_add,mul_mul_mul_comm C D]
    exact mul_le_mul (h z) (l z) (abs_nonneg _) (by positivity)⟩

theorem Fast.add (h : Fast f) (l : Fast g) : Fast (f+g) := by
  obtain ⟨u,hu,h'⟩ := h.dec
  obtain ⟨v,hv,l'⟩ := l.dec
  exact ⟨h.cont.add l.cont,min u v,lt_min hu hv,
    (h'.mono (neg_le_neg (min_le_left u v))).add (l'.mono (neg_le_neg (min_le_right u v)))⟩

theorem Fast.mul (h : Fast f) (l : Slow g) : Fast (f*g) := by
  obtain ⟨u,hu,h'⟩ := h.dec
  exact ⟨h.cont.mul l.cont,u/2,half_pos hu,
    (h'.mul (l.inc _ (half_pos hu))).mono (by linarith)⟩

theorem Slow.add (h : Slow f) (l : Slow g) : Slow (f+g) :=
  ⟨h.cont.add l.cont,fun k hk => (h.inc k hk).add (l.inc k hk)⟩
theorem Slow.mul (h : Slow f) (l : Slow g) : Slow (f*g) :=
  ⟨h.cont.mul l.cont,fun k hk =>
    ((h.inc _ (half_pos hk)).mul (l.inc _ (half_pos hk))).mono (by linarith)⟩
theorem bounded (h : Continuous f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) : Slow f := by
  have hh : Grows f 0 := ⟨|B|,abs_nonneg _,fun z => by simpa using (hb z).trans (le_abs_self B)⟩
  exact ⟨h,fun _ hk => hh.mono hk.le⟩
theorem const (a : ℝ) : Slow (fun _ : X × (ι → ℝ) => a) :=
  bounded continuous_const (fun _ => le_rfl)

theorem var (j : ι) : Slow (fun z : X × (ι → ℝ) => z.2 j) := by
  refine ⟨by fun_prop,fun k hk => ⟨1+1/k,by positivity,fun z => ?_⟩⟩
  have hz : z.2 j ^ 2 ≤ size z.2 := Finset.single_le_sum (f:=fun i => z.2 i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he := add_one_le_exp (k * size z.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ size z.2 by nlinarith),
    mul_nonneg hk.le (show 0 ≤ size z.2 + 1 - |z.2 j| by
      nlinarith [sq_abs (z.2 j),sq_nonneg (|z.2 j|-1)])]

end RenewableSelfRevision.HistoricalFieldRegular
