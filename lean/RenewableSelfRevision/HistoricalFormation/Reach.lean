import RenewableSelfRevision.HistoricalDynamics.Exhaustion
import RenewableSelfRevision.Counting.Recur
import RenewableSelfRevision.Counting.Resolvent

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open Finset HistoricalDynamics Counting Renewal.Hit Matrix
open scoped Classical Matrix.Norms.Operator

variable {S : Type} [Fintype S] (Q : Matrix S S ℝ) (r : S → ℝ)

theorem entry (hQ : ∀ i j, 0 ≤ Q i j) (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ i, r i + ∑ j, Q i j ≤ 1) (hs : spectralRadius ℂ (Q.map Complex.ofReal) < 1) :
    eventual Q r = (1-Q)⁻¹ *ᵥ r := by
  have he (n : ℕ) : flux Q r n = Q^n *ᵥ r := by
    induction n with
    | zero => simp [flux]
    | succ n ih => rw [pow_succ',← mulVec_mulVec,← ih]; rfl
  let f : Matrix S S ℝ →ₗ[ℝ] S → ℝ :=
    { toFun := fun M => M *ᵥ r
      map_add' := fun M N => add_mulVec _ _ _
      map_smul' := fun a M => smul_mulVec _ _ _ }
  have hh := (resolvent Q hs).map f.toContinuousLinearMap f.toContinuousLinearMap.continuous
  ext i
  have hc := hh.map (ContinuousLinearMap.proj i : (S → ℝ) →L[ℝ] ℝ) (by fun_prop)
  apply (flux_series hQ hr hu i).unique
  simp_rw [he]
  simpa [Function.comp_def,f] using hc

theorem illustration {a b : ℝ} (h : a = 7/10*a+1/5*b) (k : b = 1/4 + 1/5*a+1/2*b) :
    a = 5/11 ∧ b = 15/22 := by constructor <;> linarith

variable (R : S → S → Prop) (s : S)

def levels : ℕ → Finset S
  | 0 => {s}
  | n+1 => levels n ∪ univ.filter (fun y => ∃ x ∈ levels n, R x y)

theorem mono : Monotone (levels R s) := monotone_nat_of_le_succ (fun i => by
  rw [levels]; exact subset_union_left)

theorem steps {n : ℕ} {x : S} (hx : x ∈ levels R s n) : Relation.ReflTransGen R s x := by
  induction n generalizing x with
  | zero => simp [levels] at hx; rw [hx]
  | succ n ih =>
    rw [levels] at hx
    rcases mem_union.mp hx with h|h
    · exact ih h
    obtain ⟨_,i,hi,he⟩ := mem_filter.mp h
    exact .tail (ih hi) he

theorem done : ∃ n < Fintype.card S, levels R s (n+1) = levels R s n := by
  by_contra! h
  have hh (n : ℕ) (hn : n ≤ Fintype.card S) : n+1 ≤ (levels R s n).card := by
    induction n with
    | zero => simp [levels]
    | succ n ih =>
      have hm := mono R s (Nat.le_succ n)
      have ht := card_lt_card (show levels R s n ⊂ levels R s (n+1) from
        ⟨hm, fun hs => h n (by omega) (Subset.antisymm hs hm)⟩)
      specialize ih (by omega)
      omega
  exact (Nat.not_succ_le_self _) ((hh _ le_rfl).trans (card_le_univ _))

theorem closure (x : S) :
    x ∈ levels R s (Fintype.card S) ↔ Relation.ReflTransGen R s x := by
  refine ⟨steps R s,?_⟩
  obtain ⟨n,hn,he⟩ := done R s
  intro hx
  apply mono R s hn.le
  induction hx with
  | refl => exact mono R s (Nat.zero_le n) (by simp [levels])
  | @tail a b _ e ih =>
    rw [← he,levels]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,ih,e⟩)

theorem outgoing {A : Finset S} (hs : s ∈ A) {t : S} (ht : t ∉ A)
    (h : Relation.ReflTransGen R s t) : ∃ i ∈ A, ∃ j ∉ A, R i j := by
  by_contra! hh
  exact ht (cut R A (fun x hx y he => by
    by_contra hy; exact hh x hx y hy he) s hs t h)

inductive extendsBy (R : S → S → Prop) : Finset S → ℕ → Finset S → Prop
 | endAt (A : Finset S) : extendsBy R A 0 A
 | next {A B : Finset S} {k : ℕ} {x y : S} (hx : x ∈ A) (hy : y ∉ A) (he : R x y)
      (hs : extendsBy R (insert y A) k B) : extendsBy R A (k+1) B

theorem expansion (A : Finset S) (hs : s ∈ A)
    (h : ∀ t, Relation.ReflTransGen R s t) :
    extendsBy R A (Fintype.card S - A.card) univ := by
  have hu := card_le_univ A
  by_cases ha : A = univ
  · subst A; simp only [card_univ,Nat.sub_self]; exact .endAt _
  obtain ⟨t,ht⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr ha)
  obtain ⟨i,hi,j,hj,e⟩ := outgoing R s hs ht (h t)
  have hk : Fintype.card S - A.card = Fintype.card S - (insert j A).card + 1 := by
    have hc := card_le_univ (insert j A)
    rw [card_insert_of_notMem hj] at hc ⊢
    omega
  rw [hk]
  exact .next hi hj e (expansion (insert j A) (mem_insert_of_mem hs) h)
termination_by Fintype.card S - A.card
decreasing_by omega

end RenewableSelfRevision.HistoricalFormation
