import RenewableSelfRevision.Supply.Period
import RenewableSelfRevision.Sparse.Positive

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
  {i j : S} {m n d : ℕ} {R : ℝ} {v : S → ℝ}

theorem sampled_closed (nn : NN K) (hr : ∀ i j, reach K i j) (hd : 0 < d)
    (hi : reach (K^d) i j) : j ∈ component (K^d) i := by
  obtain ⟨n,hn⟩ := reach_pos (pow_nn nn d) hi
  rw [←pow_mul] at hn
  obtain ⟨m,hm⟩ := reach_pos nn (hr j i)
  have he (k : ℕ) : 0 < (K^(m+(d*n+m)*k)) j i := by
    induction k with
    | zero => simpa
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc]; exact power_join nn ih (power_join nn hn hm)
  have h := he (d-1)
  have hh : m + (d*n+m)*(d-1) = d*(m+n*(d-1)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  rw [hh,pow_mul] at h
  exact ⟨hi,pos_reach (pow_nn nn d) _ h⟩

theorem sampled_primitive (nn : NN K) (hr : ∀ i j, reach K i j) (hd : 0 < d)
    (hp : period K i ∣ d) : Primitive (block (K^d) (component (K^d) i)) := by
  let T := component (K^d) i
  have ht (a b : T) : ∀ᶠ n : ℕ in atTop, 0 < ((K^d)^n) a.val b.val := by
    obtain ⟨m,hm⟩ := reach_pos (pow_nn nn d) (component_reach a.property b.property)
    have h := eventual_return nn hd (i:=b.val) (by
      rw [period_eq nn (show i ∈ component K b.val from ⟨hr _ _,hr _ _⟩)]
      exact hp)
    have h' := (tendsto_sub_atTop_nat m).eventually h
    filter_upwards [eventually_ge_atTop m,h'] with n hn hv
    have hh := power_join (pow_nn nn d) hm (show 0 < ((K^d)^(n-m)) b.val b.val from hv)
    rwa [Nat.add_sub_of_le hn] at hh
  have hu : ∀ᶠ n : ℕ in atTop, ∀ a b : T, 0 < ((K^d)^n) a.val b.val :=
    eventually_all.mpr fun a => eventually_all.mpr (ht a)
  obtain ⟨n,hn,hu⟩ := ((eventually_gt_atTop 0).and hu).exists
  exact ⟨n,hn,fun a b => by rw [block_power (pow_nn nn d)]; exact hu a b⟩

theorem sampled_radius (nn : NN K) (hr : ∀ i j, reach K i j) (hd : 0 < d)
    (hR : 0 ≤ R) (hv : ∀ i, 0 < v i) (he : K *ᵥ v = R • v) (i : S) :
    radius (block (K^d) (component (K^d) i)) = R^d := by
  let T := component (K^d) i
  haveI : Nonempty T := ⟨⟨i,self_mem _ _⟩⟩
  apply positive_radius (v:=fun j : T => v j.val) (fun _ _ => pow_nn nn d _ _)
    (pow_nonneg hR d) (fun _ => hv _)
  ext a
  change (∑ j : T, (K^d) a.val j.val * v j.val) = (R^d • v) a.val
  rw [←sum_over T (fun j => (K^d) a.val j * v j),←Supply.eigen_power he]
  refine sum_congr rfl fun j _ => ?_
  split
  · rfl
  next hj =>
    rcases (pow_nn nn d a.val j).eq_or_lt with hz|hh
    · simp [←hz]
    exact False.elim (hj (sampled_closed nn hr hd (a.property.1.tail hh)))

end RenewableSelfRevision.Supply
