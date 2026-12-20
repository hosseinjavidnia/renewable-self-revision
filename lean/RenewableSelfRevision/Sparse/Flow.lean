import RenewableSelfRevision.Sparse.Edges

/-! Any unit circulation is bounded by the largest log root it charges.
A maximizing circulation can live on just one such component. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Entry Finset Real Relation
open scoped Classical
variable {S E : Type*} [Fintype E] [Fintype S] (G : Graph S E)
variable (v : S → ℝ) (hv : ∀ i, 0 < v i)
  (he : ∀ i, rowSum (kernel G) (component (kernel G) i) v i = root (kernel G) i * v i)

include hv in
theorem entropy_identity {x : E → ℝ} (hx : G.Flow x) :
    G.entropy x = (∑ e, x e * log (root (kernel G) (G.src e))) +
      ∑ e, x e * (log (transition G v e) - log (G.prob x e)) := by
  have hc := G.conservation x hx (fun i => log (v i))
  have h : G.entropy x = G.objective x := (G.objective_eq x hx.simplex.1).symm
  rw [h,Graph.objective]
  refine Eq.trans ?_ (add_zero _)
  rw [←sub_self (∑ e, x e * log (v (G.src e)))]
  conv_rhs => rhs; rhs; rw [←hc]
  rw [←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases (hx.simplex.1 e).eq_or_lt with hz|hp
  · simp [←hz]
  have hi := flow_internal G hx e hp
  have hr := internal_pos G e hi
  rw [Graph.score,transition,if_pos hi,log_div (mul_pos (G.pos _) (hv _)).ne'
    (mul_pos hr (hv _)).ne',log_mul (G.pos _).ne' (hv _).ne',log_mul hr.ne' (hv _).ne']
  ring

include hv he in
theorem divergence {x : E → ℝ} (hx : G.Flow x) :
    ∑ e, x e * (log (transition G v e) - log (G.prob x e)) ≤ 0 := by
  have h (e : E) : x e * (log (transition G v e) - log (G.prob x e)) ≤
      G.out x (G.src e) * transition G v e - x e := by
    rcases (hx.simplex.1 e).eq_or_lt with hz|hp
    · rw [←hz,zero_mul,sub_zero]
      exact mul_nonneg (G.out_nn x hx.simplex.1 _) (transition_nn G v hv _)
    have hh := hp.trans_le (G.le_out x hx.simplex.1 e)
    have ht := transition_pos G v hv e (flow_internal G hx e hp)
    have hr := (G.prob_pos x hx.simplex.1 e).mpr hp
    rw [←log_div ht.ne' hr.ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht hr)) hp.le).trans_eq ?_
    rw [mul_sub,mul_one,Graph.prob]
    field_simp
  refine (sum_le_sum (s:=univ) (fun e _ => h e)).trans ?_
  rw [sum_sub_distrib,sub_nonpos,hx.simplex.2,←G.out_total x hx.simplex]
  simp_rw [mul_comm (G.out x _)]
  rw [←Graph.collect (transition G v) G.src (G.out x)]
  refine sum_le_sum fun i _ => mul_le_of_le_one_left (G.out_nn x hx.simplex.1 _) ?_
  change G.out (transition G v) i ≤ 1
  rw [transition_sum G v he i]
  by_cases hz : root (kernel G) i * v i = 0
  · simp [hz]
  rw [div_self hz]

theorem supported_bound {x : E → ℝ} (hx : G.Flow x) :
    ∃ e, 0 < x e ∧ 0 < root (kernel G) (G.src e) ∧
      G.entropy x ≤ log (root (kernel G) (G.src e)) := by
  obtain ⟨v,_,hv,_,he,_⟩ := vectors (kernel_nn G)
  have hn : (univ.filter fun e => 0 < x e).Nonempty := by
    have hh : ∃ e, 0 < x e := by
      by_contra! h
      exact one_pos.not_ge (hx.simplex.2 ▸ sum_nonpos (s:=univ) (fun e _ => h e) : (1:ℝ) ≤ 0)
    obtain ⟨e,hp⟩ := hh
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨e,hm,hmax⟩ := exists_max_image _ (fun e => log (root (kernel G) (G.src e))) hn
  have hp := (mem_filter.mp hm).2
  refine ⟨e,hp,internal_pos G e (flow_internal G hx e hp),?_⟩
  rw [entropy_identity G v hv hx]
  refine (add_le_of_nonpos_right (divergence G v hv he hx)).trans ?_
  conv_rhs => rw [←one_mul (log _),←hx.simplex.2,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rcases (hx.simplex.1 a).eq_or_lt with hz|ha
  · simp [←hz]
  exact mul_le_mul_of_nonneg_left (hmax _ (mem_filter.mpr ⟨mem_univ _,ha⟩)) ha.le

end RenewableSelfRevision.Sparse
