import RenewableSelfRevision.Contract.Attractor

/-! A guard violation by one past gives a uniform forbidden block.
The time to enter the invariant box may depend on the initial capacity. -/
noncomputable section
namespace RenewableSelfRevision.Contract
open Set Filter Topology Markov Markov.Law
open scoped Classical

variable {S A I : Type*} [Fintype A] [Fintype I] {Q : Law S A}

namespace Model
variable (M : Model Q I) {i j : S} {a : A} {x y : I → ℝ} {w : List A} {B : ℝ}

theorem norm_mono (hx : 0 ≤ x) (h : x ≤ y) : ‖x‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun l =>
    (abs_of_nonneg (hx l)).trans_le ((h l).trans ((le_abs_self _).trans (norm_le_pi_norm y l)))

theorem bound_full (x : I → ℝ) : x ≤ full ‖x‖ := fun l =>
  (le_abs_self _).trans (norm_le_pi_norm x l)

variable [Fintype S]

def small (_ : S) (x : I → ℝ) := 0 ≤ x ∧ ‖x‖ ≤ M.radius + 1

theorem stays (hB : 0 ≤ B) (hx : M.small i x) (hw : M.accepted B i x w) :
    M.small (Q.last i w) (M.actual B i x w) := by
  have ha := M.legal hw
  obtain ⟨hl,hu⟩ := M.actual_bounds hB ha hx.1 le_rfl
  exact ⟨hl,(norm_mono hl hu).trans
    (M.run_stable (le_add_of_nonneg_right zero_le_one) ha hx.1 hx.2)⟩

theorem enters (hB : 0 ≤ B) :
    ∃ n : ℕ, ∀ i w, List.length w = n → M.accepted B i (full B) w →
      M.small (Q.last i w) (M.actual B i (full B) w) := by
  obtain ⟨n,hn⟩ := ((M.scales ‖(full B : I → ℝ)‖).eventually_lt_const zero_lt_one).exists
  refine ⟨n,fun i w hw ha => ?_⟩
  have he := M.legal ha
  obtain ⟨hl,hu⟩ := M.actual_bounds hB he (full_nn hB) le_rfl
  refine ⟨hl,((norm_mono hl hu).trans (M.run_bound he (full_nn hB))).trans ?_⟩
  rw [hw,add_comm]
  exact add_le_add_left hn.le _

theorem forbidden (h : ¬ M.passes) :
    ∃ (j : S) (w : List A), Q.admissible j w ∧
      ∀ B : ℝ, 0 ≤ B → ∀ x, M.small j x → ¬ M.accepted B j x w := by
  unfold passes at h
  push_neg at h
  obtain ⟨i,a,ha,hh⟩ := h
  obtain ⟨_,⟨p,hp,rfl⟩,hg⟩ := not_subset.mp hh
  have ht := M.past_limit hp (full_nn (add_nonneg M.radius_pos.le zero_le_one))
  have he := ht.eventually ((M.closed i a ha).isOpen_compl.mem_nhds hg)
  obtain ⟨n,hn⟩ := he.exists
  let j := source i p n
  let w := suffix p n
  have hl := suffix_legal hp n
  refine ⟨j,w++[a],(Q.admissible_append ..).mpr ⟨hl.1,by
    change Q.admissible (Q.last (source i p n) (suffix p n)) [a]
    rw [hl.2]
    exact ⟨ha,trivial⟩⟩,fun B hb x hx hw => ?_⟩
  have hu : x ≤ full (M.radius + 1) := fun l => (bound_full x l).trans hx.2
  obtain ⟨hl',hu'⟩ := M.actual_bounds hb hl.1 hx.1 hu
  have hd := ((M.join B _ _ _ _).mp hw).2
  have hf : Q.last j w = i := hl.2
  rw [hf] at hd
  exact hn (M.upper i a ha _ _ hl' hu' hd.2.1)

theorem forced (h : ¬ M.passes) (i : S) :
    ∃ w, Q.admissible i w ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ x, M.small i x → ¬ M.accepted B i x w := by
  obtain ⟨j,w,hw,hf⟩ := M.forbidden h
  obtain ⟨v,hv,rfl⟩ := Perron.reach_word Q i j
  refine ⟨v++w,(Q.admissible_append ..).mpr ⟨hv,hw⟩,?_⟩
  intro B hB x hx hh
  obtain ⟨hv',hw'⟩ := (M.join B i x v w).mp hh
  exact hf B hB _ (M.stays hB hx hv') hw'



variable [Nonempty S]

theorem uniform_failure (h : ¬ M.passes) :
    ∃ (N : ℕ) (d : ℝ), 0 < N ∧ 0 < d ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ i x, M.small i x → Q.probability N i (M.accepted B i x) ≤ Real.exp (-d) := by
  choose v hv hf using M.forced h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => (v i).length) Finset.univ_nonempty
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ
    (fun i => Q.weightPath i (v i)) Finset.univ_nonempty
  let d := Q.weightPath l (v l)
  refine ⟨(v j).length+1,d,Nat.succ_pos _,(Q.weightPath_pos ..).mpr (hv l),
    fun B hB i x hx => ?_⟩
  have he : d ≤ Q.probability (v i).length i (fun w => ¬ M.accepted B i x w) := by
    rw [probability,Law.expect]
    refine le_trans ?_ (Finset.single_le_sum (f:=fun w =>
      Q.weightPath i w • (@ite ℝ (¬M.accepted B i x w) (Classical.propDecidable _) 1 0))
      (fun w _ => mul_nonneg (Q.weightPath_nn ..) (by split <;> norm_num))
      ((mem_histories _ (v i)).mpr rfl))
    simpa [hf i B hB x hx] using hl i (Finset.mem_univ _)
  rw [Perron.probability_compl] at he
  apply le_trans (Perron.service_mono Q _ _ (M.join B) i x
    ((hj i (Finset.mem_univ _)).trans (Nat.le_succ _)))
  linarith [Real.add_one_le_exp (-d)]

theorem decay (h : ¬ M.passes) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ n i, Q.probability n i (M.accepted B i (full B)) ≤ C * Real.exp (-r*n) := by
  obtain ⟨N,d,hN,hd,hf⟩ := M.uniform_failure h
  let r := d/N
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hr : 0 < r := div_pos hd hp
  refine ⟨r,hr,fun B hB => ?_⟩
  obtain ⟨m,hm⟩ := M.enters hB
  refine ⟨Real.exp (d+r*m),Real.exp_pos _,fun n i => ?_⟩
  rcases le_total m n with hn|hn
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Perron.probability_split,← Real.exp_add,Nat.cast_add,
      show d+r*m + -r*((m:ℝ)+k) = d + -r*k by ring,
      ← Q.expect_const m i (Real.exp _)]
    apply Q.expect_mono
    intro v hv
    by_cases ha : M.accepted B i (full B) v
    · refine le_trans (Q.probability_mono (R:=M.accepted B (Q.last i v)
        (M.actual B i (full B) v)) ?_) ?_
      · exact fun _ _ he => ((M.join B i _ v _).mp he).2
      · rw [Real.exp_add]
        exact Perron.upper_rate Q _ _ _ (M.join B) hN hr.le
          (div_mul_cancel₀ d hp.ne').le (fun _ _ hx _ => M.stays hB hx)
          (hf B hB) _ _ _ (hm i v hv ha)
    · have he (w : List A) : ¬M.accepted B i (full B) (v++w) :=
        fun h' => ha ((M.join B i _ v w).mp h').1
      simp only [probability,he,if_false,Q.expect_const]
      exact (Real.exp_pos _).le
  · rw [← Real.exp_add]
    exact (Perron.probability_le_one ..).trans (Real.one_le_exp_iff.mpr (by
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hr.le]))

end Model
end RenewableSelfRevision.Contract



