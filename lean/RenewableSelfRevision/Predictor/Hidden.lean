import RenewableSelfRevision.Predictor.Distance

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

variable {E Y : Type*} [Fintype E] {A : Matrix E E ℝ}
    {L : E → Matrix S S ℝ} {M : E → E → Matrix S S ℝ}

def hidden (L : E → Matrix S S ℝ) (A : Matrix E E ℝ) (M : E → E → Matrix S S ℝ) :
    Matrix (S × E) (S × E) ℝ :=
  fun i j => if i.2 = j.2 then L i.2 i.1 j.1 + (if i.1 = j.1 then A i.2 i.2 else 0)
    else A i.2 j.2 * M i.2 j.2 i.1 j.1

theorem hidden_killed (h : ∀ e, Killed (L e)) (ha : Killed A)
    (hm : ∀ i j, i ≠ j → Subkernel (M i j)) :
    Killed (hidden L A M) := by
  constructor
  · rintro ⟨x,e⟩ ⟨y,d⟩ hij
    change 0 ≤ if e = d then _ else _
    by_cases hd : e = d
    · subst d
      have hh : x ≠ y := fun he => hij (by rw [he])
      simpa [hidden,hh] using (h e).off _ _ hh
    · rw [if_neg hd]
      exact mul_nonneg (ha.off _ _ hd) ((hm _ _ hd).nn _ _)
  rintro ⟨x,e⟩
  rw [Fintype.sum_prod_type,sum_comm]
  refine (sum_le_sum ?_).trans (ha.rows e)
  intro d _
  by_cases hd : e = d
  · subst d
    simp [hidden,sum_add_distrib,(h e).rows x]
  simp only [hidden,hd,if_false,←mul_sum]
  exact mul_le_of_le_one_right (ha.off _ _ hd) ((hm _ _ hd).rows x)

def alive (ν : S → ℝ) (P : Matrix S S ℝ) := ∑ j, (ν ᵥ* P) j

def posterior (ν : S → ℝ) (P : Matrix S S ℝ) := fun j => (ν ᵥ* P) j / alive ν P

variable {ν : S → ℝ}

theorem alive_eq (ν : S → ℝ) (P : Matrix S S ℝ) :
    alive ν P = payoff ν P 1 := by
  simp only [alive,payoff,Matrix.vecMul,Matrix.mulVec,dotProduct,
    Pi.one_apply,mul_one,mul_sum]
  rw [sum_comm]

theorem alive_range (hn : Law ν) (hp : Subkernel P) : alive ν P ∈ Icc (0:ℝ) 1 := by
  rw [alive_eq]
  exact payoff_range hn hp (fun _ => ⟨zero_le_one,le_rfl⟩)

theorem vec_nn (hn : Law ν) (hp : Subkernel P) (j : S) : 0 ≤ (ν ᵥ* P) j :=
  sum_nonneg fun _ _ => mul_nonneg (hn.nn _) (hp.nn _ _)

theorem posterior_law (hn : Law ν) (hp : Subkernel P) (hl : 0 < alive ν P) :
    Law (posterior ν P) := by
  refine ⟨fun j => div_nonneg (vec_nn hn hp _) hl.le,?_⟩
  unfold posterior
  rw [←sum_div]
  exact div_self hl.ne'

theorem bayes (hl : 0 < alive ν P) (j : S) :
    alive ν P * posterior ν P j = (ν ᵥ* P) j := mul_div_cancel₀ _ hl.ne'

theorem no_mass (hn : Law ν) (hp : Subkernel P) (hl : ¬0 < alive ν P) :
    ν ᵥ* P = 0 := by
  funext j
  exact le_antisymm ((single_le_sum (f:=fun i => (ν ᵥ* P) i)
    (fun _ _ => vec_nn hn hp _) (mem_univ j)).trans (le_of_not_gt hl)) (vec_nn hn hp j)

theorem continuation (hn : Law ν) (hp : Subkernel P) (R : Matrix S S ℝ) :
    alive ν (P*R) = alive ν P * alive (posterior ν P) R := by
  unfold alive
  rw [←Matrix.vecMul_vecMul]
  by_cases he : 0 < alive ν P
  · simp only [Matrix.vecMul,dotProduct,mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    change (ν ᵥ* P) k * R k j = alive ν P * (posterior ν P k * R k j)
    rw [←mul_assoc,bayes he]
  · have hh : alive ν P = 0 := le_antisymm (le_of_not_gt he) (alive_range hn hp).1
    rw [no_mass hn hp he,Matrix.zero_vecMul]
    simp

theorem semigroup_survival (hn : Law ν) (h : Killed Q) (ht : 0 ≤ t) (u : ℝ) :
    alive ν (flow Q (t+u)) = alive ν (flow Q t) *
      alive (posterior ν (flow Q t)) (flow Q u) := by
  rw [flow_add,continuation hn (h.subkernel ht)]

variable [Fintype Y] {K : Y → Matrix S S ℝ}

structure Marked (Q : Matrix S S ℝ) (t : ℝ) (K : Y → Matrix S S ℝ) : Prop where
  nn : ∀ y i j, 0 ≤ K y i j
  total : ∑ y, K y = flow Q t

theorem Marked.subkernel (hm : Marked Q t K) (hq : Killed Q) (ht : 0 ≤ t) (y : Y) :
    Subkernel (K y) := by
  refine ⟨hm.nn y,fun i => (sum_le_sum ?_).trans ((hq.subkernel ht).rows i)⟩
  intro j _
  rw [←hm.total,Matrix.sum_apply]
  exact single_le_sum (f:=fun y => K y i j) (fun _ _ => hm.nn _ _ _) (mem_univ y)

theorem Marked.partition (hm : Marked Q t K) (ν : S → ℝ) :
    ∑ y, alive ν (K y) = alive ν (flow Q t) := by
  rw [←hm.total]
  simp only [alive,Matrix.vecMul,dotProduct,Matrix.sum_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

theorem marked_continuation (hm : Marked Q t K) (hn : Law ν) (h : Killed Q) (ht : 0 ≤ t)
    (R : Y → Matrix S S ℝ) :
    ∑ y, alive ν (K y * R y) = ∑ y, alive ν (K y) * alive (posterior ν (K y)) (R y) :=
  sum_congr rfl fun y _ => continuation hn (hm.subkernel h ht y) _

end RenewableSelfRevision.Predictor

