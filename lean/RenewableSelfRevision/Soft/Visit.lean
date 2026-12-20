import RenewableSelfRevision.Markov.History
import Mathlib.Topology.Order.MonotoneConvergence

/-! Following a changed destination by a bounded first-visit detour.
The detour is entirely on the comparison chain. -/
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) (j : S)

def miss : ℕ → S → ℝ
  | 0,i => if i = j then 0 else 1
  | n+1,i => if i = j then 0 else Q.avg (miss n) i

theorem miss_nn (n : ℕ) (i : S) : 0 ≤ miss Q j n i := by
  induction n generalizing i with
  | zero => rw [miss]; split <;> norm_num
  | succ n ih =>
    rw [miss]; split
    · exact le_rfl
    exact Q.avg_lower ih i

theorem miss_le (n : ℕ) (i : S) : miss Q j n i ≤ 1 := by
  induction n generalizing i with
  | zero => rw [miss]; split <;> norm_num
  | succ n ih =>
    rw [miss]; split
    · exact zero_le_one
    exact Q.avg_upper ih i

theorem miss_anti (i : S) : Antitone (fun n => miss Q j n i) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  induction n generalizing i with
  | zero =>
    rw [miss,miss]; split
    · exact le_rfl
    exact Q.avg_upper (miss_le Q j 0) i
  | succ n ih =>
    rw [miss,miss]
    split
    · exact le_rfl
    exact Q.avg_mono ih i

variable [Fintype S]

theorem miss_limit (i : S) : Tendsto (fun n => miss Q j n i) atTop (𝓝 0) := by
  let u := fun k => ⨅ n, miss Q j n k
  have hn : ∀ k, 0 ≤ u k := fun k => le_ciInf (fun n => miss_nn Q j n k)
  have hz : u j = 0 := by
    refine le_antisymm ?_ (hn j)
    exact (ciInf_le (f:=fun n => miss Q j n j) ⟨0,by rintro _ ⟨n,rfl⟩; exact miss_nn ..⟩ 0).trans
      (by simp [miss])
  have ht (k : S) : Tendsto (fun n => miss Q j n k) atTop (𝓝 (u k)) :=
    tendsto_atTop_ciInf (miss_anti Q j k) ⟨0,by rintro _ ⟨n,rfl⟩; exact miss_nn ..⟩
  have ha (k : S) : u k ≤ Q.avg u k := by
    have hh : Tendsto (fun n => Q.avg (miss Q j n) k) atTop (𝓝 (Q.avg u k)) :=
      tendsto_finset_sum _ (fun a _ => (ht _).const_mul _)
    refine le_of_tendsto_of_tendsto ((ht k).comp (tendsto_add_atTop_nat 1)) hh ?_
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply,miss]
      split
      · exact Q.avg_lower (miss_nn Q j n) k
      · exact le_rfl
  obtain ⟨k,_,hk⟩ := exists_max_image univ u ⟨j,mem_univ _⟩
  have he := Q.propagate_min (u := fun x => -u x) (m := -u k)
    (fun l => neg_le_neg (hk l (mem_univ _)))
    (fun l => by simpa [avg,mul_neg] using neg_le_neg (ha l)) (i:=k) rfl
  have he' : u i = 0 := (neg_injective ((he i).trans (he j).symm)).trans hz
  exact he' ▸ ht i

theorem uniform_visit {p : ℝ} (hp : p < 1) :
    ∃ M : ℕ, ∀ i j, p ≤ 1 - miss Q j M i := by
  have h (i j : S) := (miss_limit Q j i).eventually_lt_const (sub_pos.mpr hp)
  obtain ⟨M,hl⟩ := (eventually_all.mpr fun i => eventually_all.mpr (h i)).exists
  exact ⟨M,fun i j => by linarith [hl i j]⟩

end RenewableSelfRevision.Soft
