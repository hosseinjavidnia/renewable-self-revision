import RenewableSelfRevision.Contract.Current

noncomputable section
namespace RenewableSelfRevision.Contract.Pool
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A ι : Type*} [Fintype A] [Fintype S] [Fintype ι] {I : ι → Type*}
  [∀ j, Fintype (I j)] (Q : Law S A) (P : ∀ j, Cells S A (I j))
  {i : S} {w : List A} {B : ℝ}
open Joint Routed Real Finset
variable [Nonempty S] (o : S) {m : Type*} [Fintype m] (M : Perron.Block S A)
    (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)

theorem current_gap {D : Set (Critical Q P o → ℝ)}
    (check : Checks S A (Critical Q P o)) (h : ¬ Passing Q P o)
    (hq : Q = (biased M J t).eigen.law) :
    ∃ r : ℝ, r < basePrice M J t (target Q o J) ∧ ∀ B, 0 < B → ∀ i,
      Upper.gammaSup M.weight (event Q P o J D check) i B ≤ r := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  let Y := net (charges P j)
  obtain ⟨s,hs,C,hC,hh⟩ := (Perron.Block.normalized_loss Y o Q (lt_of_not_ge hj)).exists
  let b := basePrice M J t (target Q o J)
  let p := (Perron.Block.ofLaw Q).pressure Y (-s)
  have hp : p < 0 := exp_lt_one_iff.mp hs
  obtain ⟨r,hr,hr'⟩ := exists_between (show b+p < b by linarith)
  obtain ⟨U,hu⟩ := max_gauge (m:=m)
  have hl : Joint.lift Q (observation Q P o J) (signal (Critical Q P o) m)
      M id J t (target Q o J) := by
    subst Q
    exact ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  let F := event Q P o J D check
  have he : F = counted Q (observation Q P o J)
      (signal (Critical Q P o) m) (Read Q P o D check) currentSize := by
    funext B ε i w
    unfold F
    rw [event,counted,mark_sum]
  obtain ⟨k,hk,_⟩ := bounded_weights _ _ _ _ _ _ _ _ (Read Q P o D check) _ hl hu
  rw [← he] at hk
  have hc := zero_lt_one.trans_le hC
  refine ⟨r,hr',fun B hB i => ?_⟩
  obtain ⟨ε,hε,he'⟩ := ((Upper.remove_costs hr (‖t‖*U) (k + log C + s*B)).and
    eventually_mem_nhdsWithin).exists
  refine le_trans (sInf_le (show Upper.timeSup M.weight F i B ε ∈ _
    from ⟨ε,he',rfl⟩)) (limsup_le_of_le (h:=?_))
  filter_upwards [hε,eventually_gt_atTop (0:ℕ)] with n hn hn'
  refine (Upper.rateOf_mono n ?_).trans_eq (Upper.rateOf_exp hn' r)
  let W := (histories A n).filter (F B ε i)
  have hw (w) (hm : w ∈ W) := (mem_histories ..).mp (mem_filter.mp hm).1
  have hw' : ∀ w ∈ W, 0 < Q.weightPath i w → Q.accumulated Y i w ≤ B := by
    intro w h' _
    have ht := ((P j).outer Q ((mem_filter.mp h').2.1.1 j)).2
    have hu' := ((run_le (le_refl (0:ℝ)) _ _).mp (ht _ [] (List.append_nil _).symm)).1
    rwa [book_sum,zero_add] at hu'
  rw [Upper.mass,←sum_filter]
  calc
    _ ≤ exp (n*(b+‖t‖*U*ε)+k) * ∑ w ∈ W, Q.weightPath i w := by
      rw [mul_sum]
      refine sum_le_sum fun w hm => ?_
      rw [←hw w hm]
      exact hk B ε hB he' i w (mem_filter.mp hm).2
    _ ≤ exp (n*(b+‖t‖*U*ε)+k) * (C * exp (s*B+n*p)) :=
      mul_le_mul_of_nonneg_left (hh B i n W hw hw') (exp_pos _).le
    _ ≤ _ := by
      rw [←exp_log hc,←exp_add,←exp_add,exp_le_exp]
      linarith

end RenewableSelfRevision.Contract.Pool

