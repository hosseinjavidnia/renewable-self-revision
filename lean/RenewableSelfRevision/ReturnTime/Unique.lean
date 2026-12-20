import RenewableSelfRevision.ReturnTime.Invariant
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open Filter Set
open scoped ENNReal Classical
variable {S : Type*} {K : Rows S} {u v : Mass S}

theorem finite_at (hu : ∑' i, u i = 1) (i : S) : u i < ⊤ :=
  (ENNReal.le_tsum (f:=u) i).trans_lt (hu.trans_lt ENNReal.one_lt_top)

theorem compare (rows : ∀ i, ∑' j, K i j = 1)
    (pos : ∀ i j, 0 < K i j) (hu : ∑' i, u i = 1)
    (hv : ∑' i, v i = 1) (su : send u K = u) (sv : send v K = v)
    {i : S} (hi : v i < u i) : False := by
  let w := fun i => min (u i) (v i)
  have ha : w ≤ u := fun _ => min_le_left _ _
  have hb : w ≤ v := fun _ => min_le_right _ _
  have hh : send w K ≤ w := fun j =>
    le_min ((send_mono K ha j).trans_eq (congrFun su j))
      ((send_mono K hb j).trans_eq (congrFun sv j))
  have hw : send w K = w := exact_mass
    ((ENNReal.tsum_le_tsum ha).trans_lt (hu.trans_lt ENNReal.one_lt_top)).ne hh (mass rows w)
  have he (j : S) : w j < u j := by
    have hh' : send w K j < send u K j := by
      have hf : send w K j < ⊤ := (congrFun hw j).trans_lt ((ha j).trans_lt (finite_at hu j))
      have ht : K i j < ⊤ := finite_at (rows i) j
      exact ENNReal.tsum_lt_tsum hf.ne (fun k => mul_le_mul' (ha k) le_rfl)
        ((ENNReal.mul_lt_mul_right (pos i j).ne' ht.ne).mpr ((hb i).trans_lt hi))
    rwa [su,hw] at hh'
  have hl (j : S) : v j < u j := (min_lt_iff.mp (he j)).resolve_left (lt_irrefl _)
  exact (ENNReal.tsum_lt_tsum (hv.trans_ne ENNReal.one_ne_top)
    (fun j => (hl j).le) hi).ne (hv.trans hu.symm)

theorem unique (rows : ∀ i, ∑' j, K i j = 1)
    (pos : ∀ i j, 0 < K i j) (hu : ∑' i, u i = 1)
    (hv : ∑' i, v i = 1) (su : send u K = u) (sv : send v K = v) :
    u = v := by
  ext i
  exact le_antisymm (le_of_not_gt (compare rows pos hu hv su sv))
    (le_of_not_gt (compare rows pos hv hu sv su))

variable {P : Chain S} {h : Mass S}

def stationary (P : Chain S) (h : Mass S) (o i : S) :=
  occupation P h o i / dot (P.green o) h

theorem unit [Countable S] (D : Drift P h) (o : S) :
    ∑' i, stationary P h o i = 1 := by
  simp only [stationary,div_eq_mul_inv,ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (finite_cycle D o).1.ne' (finite_cycle D o).2.ne

theorem positive [Countable S] (D : Drift P h) (o i : S) :
    0 < stationary P h o i :=
  ENNReal.div_pos (ENNReal.mul_pos (P.present o i).ne' (D.positive i).ne').ne'
    (finite_cycle D o).2.ne

theorem invariant [Countable S] (D : Drift P h) (o : S)
    (ht : ∀ i, ∑' j, sample P h i j = 1) :
    send (stationary P h o) (sample P h) = stationary P h o := by
  ext i
  have hh := congrFun (fixed D o ht) i
  simp only [stationary,send,div_eq_mul_inv,mul_right_comm _ (dot (P.green o) h)⁻¹,
    ENNReal.tsum_mul_right]
  rw [show (∑' j, occupation P h o j * sample P h j i) = _ from hh]

end RenewableSelfRevision.ReturnTime
