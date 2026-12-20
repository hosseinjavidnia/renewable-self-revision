import RenewableSelfRevision.Counting.Sure
import RenewableSelfRevision.Renewal.Hit

/-! N carries successful unmarked periods. The difference K - N
is the mass of actual marked changes, possibly parallel to an unmarked
transition with the same endpoint. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Renewal Finset
open scoped Classical
variable {S : Type} [Fintype S] {K : S → S → ℝ} {μ : S → ℝ}
variable {N : S → S → ℝ} {C : Set S}

theorem smaller_row (hs : ∀ i, ∑ j, K i j ≤ 1) (hle : ∀ i j, N i j ≤ K i j)
    (i : S) : ∑ j, N i j ≤ 1 :=
  (sum_le_sum (fun j _ => hle i j)).trans (hs i)

theorem lift_set (hs : ∀ i, ∑ j, K i j ≤ 1) (hle : ∀ i j, N i j ≤ K i j)
    {A : Set S} (ha : stochasticSet N A) :
    stochasticSet K A ∧ ∀ i ∈ A, ∀ j, N i j = K i j := by
  have he (i) (hi : i ∈ A) := (ha i hi).1
  have same (i) (hi : i ∈ A) (j) : N i j = K i j :=
    (sum_eq_sum_iff_of_le (s:=univ) (fun k _ => hle i k)).mp
      (le_antisymm (sum_le_sum (fun k _ => hle i k)) ((hs i).trans (he i hi).ge))
        j (mem_univ j)
  refine ⟨?_,same⟩
  intro i hi
  rw [← funext (same i hi)]
  exact ha i hi

omit [Fintype S] in
theorem lift_path (hle : ∀ i j, N i j ≤ K i j)
    {x y : S} (e : follows N x y) : follows K x y := by
  induction e with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.tail ih (lt_of_lt_of_le h (hle _ _))

theorem unmarked_zero (p : Class K C) (hs : ∀ i, ∑ j, K i j ≤ 1)
    (hn : ∀ i j, 0 ≤ N i j) (hle : ∀ i j, N i j ≤ K i j)
    (mark : ∃ i ∈ C, ∃ j, N i j < K i j)
    {x : S} (hx : x ∈ C) : survival N x = 0 := by
  have hs' := smaller_row hs hle
  apply (survival_nonneg hn hs' x).eq_of_not_lt _ |>.symm
  intro hp
  let δ : S → ℝ := fun i => if i = x then 1 else 0
  have hd : ∀ i, 0 ≤ δ i := by intro i; unfold δ; split <;> simp
  have hm := (weighted_pos hd (survival_nonneg hn hs')).mpr
    ⟨x,by simp [δ],hp⟩
  obtain ⟨A,ha,y,hy,a,hδ,he⟩ := reached_of_positive_limit hd hn hs' hm
  obtain ⟨i,hi,j,hj⟩ := mark
  have hea : a = x := by by_contra hb; simp [δ,hb] at hδ
  subst a
  have hy' := stays p.closed hx (lift_path hle he)
  obtain ⟨hc,hh⟩ := lift_set hs hle ha
  exact hj.ne (hh i (stays hc hy (p.linked y hy' i hi)) j)

theorem unmarked_full (p : Class K C) (hs : ∀ i, ∑ j, K i j ≤ 1)
    (hn : ∀ i j, 0 ≤ N i j) (hle : ∀ i j, N i j ≤ K i j)
    (mark : ¬∃ i ∈ C, ∃ j, N i j < K i j)
    {x : S} (hx : x ∈ C) : survival N x = 1 := by
  refine stochastic_survival hn (smaller_row hs hle) (A:=C) ?_ x hx
  intro i hi
  have he (j) : N i j = K i j :=
    (hle i j).eq_of_not_lt fun h => mark ⟨i,hi,j,h⟩
  rw [funext he]
  exact p.closed _ hi

end RenewableSelfRevision.Counting
