import RenewableSelfRevision.GraphAudit.Toward
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

theorem interval_mass (R : S → S → Prop) (s r : S) (k : Rates) (E : ℕ) (a : State S) :
    mass R s r k E a ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (limit _ _ _ _ _ _) (Filter.Eventually.of_forall
    (fun n => interval R s r k E n a))

def legal (S : Type) [Fintype S] (E : ℕ) : Finset (State S) :=
  Finset.univ.image (fun i : Finset S × Bool × Fin (E+1) => ⟨i.1,i.2.1,i.2.2.val⟩)

theorem legal_iff (a : State S) : a ∈ legal S E ↔ Good E a := by
  constructor
  · intro h
    obtain ⟨⟨b,i,j⟩,_,rfl⟩ := mem_image.mp h
    exact Nat.le_of_lt_succ j.isLt
  intro h
  exact mem_image.mpr ⟨(a.active,a.installed,⟨a.stock,Nat.lt_succ_of_le h⟩),mem_univ _,rfl⟩

theorem bottom (f : State S → ℝ) (E : ℕ) :
    ∃ a : State S, Good E a ∧ ∀ x, Good E x → f a ≤ f x := by
  obtain ⟨a,ha,hm⟩ := exists_min_image (legal S E) f
    ⟨initial S,(legal_iff _).mpr (Nat.zero_le _)⟩
  exact ⟨a,(legal_iff _).mp ha,fun x h => hm x ((legal_iff _).mpr h)⟩

theorem charge {a : State S} {j : Tag S} (ha : Good E a) (hn : ¬ready E a)
    (hj : j ∈ enabled R s r E a) (hf : floor k ≤ weight k j)
    {d : ℝ} (hd : d ≤ 1) (hm : ∀ x, Good E x → d ≤ mass R s r k E x) :
    floor k * (mass R s r k E (move s a j)-d) ≤
      k.exit + cap k (Fintype.card S)*(mass R s r k E a-d) := by
  let f := mass R s r k E
  let U := enabled R s r E a
  let t := total R s r k E a
  have he := harmonic hn R s r k
  have hx : ∑ i ∈ U, weight k i * (f (move s a i)-d) =
      k.exit * d + t * (f a-d) := by
    simp only [f,U,mul_sub,sum_sub_distrib,← sum_mul,←he,t,total]
    ring
  have hh : ∀ i ∈ U, 0 ≤ f (move s a i)-d :=
    fun i hi => sub_nonneg.mpr (hm _ (safe ha hi))
  calc
    _ ≤ weight k j * (f (move s a j)-d) := mul_le_mul_of_nonneg_right hf (hh j hj)
    _ ≤ ∑ i ∈ U, weight k i * (f (move s a i)-d) :=
      single_le_sum (fun i hi => mul_nonneg (nonnegative k i) (hh i hi)) hj
    _ = _ := hx
    _ ≤ _ := add_le_add (mul_le_of_le_one_right k.he.le hd)
      (mul_le_mul_of_nonneg_right (upper _ _ _ _ _ _) (sub_nonneg.mpr (hm _ ha)))

end RenewableSelfRevision.GraphAudit
