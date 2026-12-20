import RenewableSelfRevision.Ensemble.Readmission
import RenewableSelfRevision.Ensemble.Calls
import RenewableSelfRevision.Formation.Counts

open Real Set Matrix Finset
open RenewableSelfRevision.Sparse RenewableSelfRevision.Perron RenewableSelfRevision.Sensitivity
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] {b u q l D : ℝ} (T : Machine S b u q l D) (o : S)

def ClosedAt := ∀ i ∈ component T.K o, ∀ j, 0 < T.K i j → j ∈ component T.K o

theorem internal (h : T.ClosedAt o) (i : component T.K o) (L : Matrix S S ℝ)
    (hl : NN L) (hs : NN (T.K-L)) :
    ((block L (component T.K o)) *ᵥ 1) i = (L *ᵥ 1) i.val := by
  simp only [block,mulVec,dotProduct,Pi.one_apply,mul_one,submatrix_apply,←sum_over]
  refine sum_congr rfl ?_
  intro j _
  split
  · rfl
  rename_i hj
  have hh : T.K i.val j ≤ 0 := le_of_not_gt fun he => hj (h i i.2 j he)
  exact le_antisymm (hl _ _) ((sub_nonneg.mp (hs i j)).trans hh)

/-- The clock starts on a paid visit to o. Successor weights retain
all typed state information because no positive edge can leave. -/
def closed (h : T.ClosedAt o) : Machine (component T.K o) b u q l D where
  K := block T.K (component T.K o)
  J := block T.J (component T.K o)
  ν i := if i.val = o then 1 else 0
  start := ⟨⟨o,self_mem T.K o⟩,by simp⟩
  init i := by simp only [Pi.zero_apply]; split <;> norm_num
  nn _ _ := T.nn _ _
  marked _ _ := T.marked _ _
  sub _ _ := T.sub _ _
  row i := by
    rw [T.internal o h i _ T.nn (by intro i j; simp)]
    exact T.row _
  turns i := by
    rw [T.internal o h i _ T.marked T.sub]
    exact T.turns _
  hb := T.hb
  hu := T.hu
  hq := T.hq
  hl := T.hl
  hD := T.hD

theorem access (h : T.ClosedAt o) :
    ∀ i j, reach (T.closed o h).K i j := irreducible T.K o

theorem edge_mark (i : S) : ∃ j, 0 < T.J i j := by
  by_contra! h
  have hm := T.turns i
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one] at hm
  exact (not_lt_of_ge (sum_nonpos (fun j _ => h j))) ((half_pos (T.hb.trans T.hl)).trans_le hm)

variable (hi : ∀ i j, reach T.K i j)

def tagged : Block S (Bool × S) where
  dest _ a := a.2
  p i a := if a.1 then T.J i a.2 else (T.K-T.J) i a.2
  nn i a := by
    split
    · exact T.marked _ _
    exact T.sub _ _
  live i := by
    obtain ⟨j,hj⟩ := T.edge_mark i
    exact ⟨(true,j),hj⟩
  reach i j := by
    refine Relation.ReflTransGen.mono ?_ (hi i j)
    intro k t hk
    by_cases h : 0 < T.J k t
    · exact ⟨(true,t),h,rfl⟩
    exact ⟨(false,t),sub_pos.mpr (lt_of_le_of_lt (le_of_not_gt h) hk),rfl⟩

def eventCode (_ : S) (a : Bool × S) : ℝ := if a.1 then 1 else 0

theorem tagged_op (v : S → ℝ) : (T.tagged hi).op v = T.K *ᵥ v := by
  funext i
  simp only [Block.op_apply,tagged,Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib,
    Bool.false_eq_true,if_false,if_true,sub_apply,mulVec,dotProduct]
  exact sum_congr rfl fun _ _ => by ring

variable [Nonempty S]

theorem internal_rate : l ≤ (T.tagged hi).eigen.root ∧ (T.tagged hi).eigen.root ≤ D := by
  let i := Classical.arbitrary S
  constructor
  · refine (T.tagged hi).eigen.root_lower i (x:=1) (fun _ => one_pos) ?_
    rw [tagged_op]
    exact fun j => by simpa using (T.row j).1
  refine (T.tagged hi).eigen.root_upper i (x:=1) (fun _ => one_pos) ?_
  rw [tagged_op]
  exact fun j => by simpa using (T.row j).2

theorem agreement : (T.tagged hi).eigen.root = T.root := by
  let e := (T.tagged hi).eigen
  have he (j : S) : (T.K *ᵥ e.v) j = e.root * e.v j := by rw [←T.tagged_op hi]; exact e.row _
  obtain ⟨i,hj⟩ := T.start
  exact le_antisymm (Supply.lower T.nn (w:=e.v) ⟨i,⟨i,hj,.refl⟩,e.positive i⟩
      (fun j _ => (he j).ge))
    (Supply.upper T.nn e.positive e.pos.le (fun j _ => (he j).le))

theorem frequency_formula :
    let e := (T.tagged hi).eigen
    mean eventCode o e.law = e.left o (T.J *ᵥ e.v) / e.root := by
  intro e
  rw [mean,Markov.Law.mean_weight,Block.Eigen.left_apply,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [Markov.Law.row,smul_eq_mul,Fintype.sum_prod_type,Fintype.sum_bool,eventCode,
    Bool.false_eq_true,if_false,if_true,mul_one,mul_zero,sum_const_zero,add_zero]
  have hw (j : S) : e.law.p i (true,j) = T.J i j * e.v j / (e.root*e.v i) := rfl
  simp only [hw,←sum_div,mulVec,dotProduct]
  have hp := e.positive i
  have hr := e.pos
  field_simp

end RenewableSelfRevision.Ensemble.Machine
