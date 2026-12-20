import RenewableSelfRevision.GraphAudit.Kernel
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

def initial (S : Type) : State S := ⟨∅,false,0⟩
abbrev rate (k : Rates) (S : Type) [Fintype S] := cap k (Fintype.card S)
theorem rate_pos (k : Rates) (s : S) : 0 < rate k S :=
  lt_of_lt_of_le (positive (fun _ _ => False) s s k 0 (initial S)) (upper _ _ _ _ _ _)

theorem load (R : S → S → Prop) (s r : S) (k : Rates) (x n : ℕ) (h : x+n=E) :
    (k.credit/rate k S)^n ≤ curve R s r k E n ⟨univ,true,x⟩ := by
  induction n generalizing x with
  | zero => simp only [Nat.add_zero] at h; simp [curve,ready,h]
  | succ n ih =>
    rw [pow_succ']
    refine le_trans (mul_le_mul_of_nonneg_left (ih (x+1) (by omega))
      (div_pos k.hc (rate_pos k s)).le) ?_
    have he : Tag.credit ∈ enabled R s r E ⟨univ,true,x⟩ := by
      rw [mem]
      exact ⟨mem_univ _,rfl,by dsimp; omega⟩
    exact step k n he

theorem reach (s r : S) (k : Rates) (E : ℕ) {A : Finset S} {n : ℕ}
    (h : extendsBy R A n univ) :
    (k.gain/rate k S)^n * (k.install/rate k S * (k.credit/rate k S)^E) ≤
      curve R s r k E (n+(E+1)) ⟨A,false,0⟩ := by
  generalize he : (univ : Finset S) = B at h
  induction h with
  | endAt D =>
    subst D
    rw [pow_zero,one_mul,zero_add]
    refine le_trans (mul_le_mul_of_nonneg_left (load R s r k 0 E (zero_add E))
      (div_pos k.hi (rate_pos k s)).le) ?_
    have hi : Tag.install ∈ enabled R s r E ⟨univ,false,0⟩ := by
      rw [mem]
      exact ⟨mem_univ _,rfl⟩
    exact step k E hi
  | @next A B n x y hx hy e _ ih =>
    rw [pow_succ',mul_assoc,show n + 1 + (E+1) = n + (E+1) + 1 by omega]
    refine le_trans (mul_le_mul_of_nonneg_left (ih he)
      (div_pos k.hg (rate_pos k s)).le) ?_
    have hi : Tag.gain x y ∈ enabled R s r E ⟨A,false,0⟩ := by
      rw [mem]
      exact ⟨hx,hy,e⟩
    exact step k _ hi

def bound (k : Rates) (m E : ℕ) :=
  k.start*k.gain^(m-1)*k.install*k.credit^E/(cap k m)^(m+E+1)

theorem build (r : S) (k : Rates) (E : ℕ) (h : ∀ t, Relation.ReflTransGen R s t) :
    bound k (Fintype.card S) E ≤ curve R s r k E (Fintype.card S+E+1) (initial S) := by
  let m := Fintype.card S
  haveI : Nonempty S := ⟨s⟩
  have hm : 1 ≤ m := Fintype.card_pos
  have ha := expansion R s {s} (mem_singleton_self _) h
  rw [card_singleton] at ha
  have he : Tag.activate ∈ enabled R s r E (initial S) := by rw [mem]; simp [initial]
  have hc := (mul_le_mul_of_nonneg_left (reach s r k E ha) (div_nonneg k.hs (rate_pos k s).le)).trans
    (step k _ he)
  rw [show Fintype.card S - 1 + (E+1) + 1 = Fintype.card S+E+1 by unfold m at hm; omega] at hc
  apply le_trans _ hc
  apply le_of_eq
  unfold bound rate
  rw [show Fintype.card S + E + 1 = 1 + (Fintype.card S-1) + 1 + E by unfold m at hm; omega,
    pow_add,pow_add,pow_add,pow_one,div_pow,div_pow]
  simp only [div_mul_div_comm]
  ring

end RenewableSelfRevision.GraphAudit
