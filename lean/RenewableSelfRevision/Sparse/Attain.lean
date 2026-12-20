import RenewableSelfRevision.Sparse.Flow

noncomputable section
namespace RenewableSelfRevision.Sparse
open Entry Finset Real Relation
open scoped Classical
variable {S E : Type*} [Fintype E] [Fintype S] (G : Graph S E)

theorem supported_flow (o : S) (hr : 0 < root (kernel G) o) :
    ∃ x, G.Flow x ∧ G.entropy x = log (root (kernel G) o) ∧
      ∀ e, 0 < x e → G.same o (G.src e) := by
  obtain ⟨v,l,hv,hl,he,hf⟩ := vectors (kernel_nn G)
  let C := component (kernel G) o
  let Z := ∑ i, if i ∈ C then l i * v i else 0
  have hz : 0 < Z := by
    refine sum_pos' (fun i _ => ?_) ⟨o,mem_univ _,?_⟩
    · split; exact (mul_pos (hl _) (hv _)).le; exact le_rfl
    rw [if_pos (show o ∈ C from self_mem _ _)]
    exact mul_pos (hl _) (hv _)
  let μ := fun i => if i ∈ C then l i * v i / Z else 0
  let x := fun e => μ (G.src e) * transition G v e
  have hnn (i : S) : 0 ≤ μ i := by
    dsimp [μ]
    split; exact (div_pos (mul_pos (hl _) (hv _)) hz).le; exact le_rfl
  have hmu : ∑ i, μ i = 1 := by
    trans Z / Z
    · simp [μ,Z,sum_div,ite_div]
    exact div_self hz.ne'
  have hout (i : S) : G.out x i = μ i := by
    have hh : G.out x i = μ i * G.out (transition G v) i := by
      rw [Graph.out,Graph.out,mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases hs : G.src e = i <;> simp [x,hs]
    rw [hh,transition_sum G v he i]
    by_cases hi : i ∈ C
    · rw [root_eq hi,div_self (mul_pos hr (hv i)).ne',mul_one]
    simp [μ,hi]
  have hin (j : S) : G.incoming x j = μ j := by
    by_cases hj : j ∈ C
    · have hcol : colSum (kernel G) C l j = root (kernel G) o * l j := by
        unfold C
        rw [←root_eq hj,←component_eq hj]
        exact hf _
      have hh : G.incoming x j =
          colSum (kernel G) C l j * v j / (Z * root (kernel G) o) := by
        rw [Graph.incoming,col_kernel,sum_mul,sum_div]
        refine sum_congr rfl fun e _ => ?_
        by_cases hd : G.dst e = j
        · by_cases hs : G.src e ∈ C
          · have hm : G.dst e ∈ component (kernel G) (G.src e) := by
              rw [hd,component_eq hs]
              exact hj
            simp only [x,μ,transition,if_pos hs,if_pos hm,if_pos hd,if_pos (And.intro hs hd),
              root_eq hs]
            rw [hd]
            have := hv (G.src e)
            field_simp
          simp [x,hd,μ,hs]
        simp [hd]
      rw [hh,hcol,show μ j = l j * v j / Z from if_pos hj]
      field_simp
    rw [show μ j = 0 from if_neg hj]
    refine sum_eq_zero fun e _ => ?_
    by_cases hs : G.src e ∈ C
    · by_cases hd : G.dst e = j
      · have hm : G.dst e ∉ component (kernel G) (G.src e) := by
          rw [hd,component_eq hs]
          exact hj
        simp [x,transition,hm]
      simp [hd]
    simp [x,μ,hs]
  have hh : ∑ e, x e = 1 := by
    rw [←hmu,show μ = G.out x from (funext hout).symm]
    simpa only [Graph.out,mul_one] using (Graph.collect x G.src (fun _ => 1)).symm
  have hx : G.Flow x := ⟨⟨fun e => mul_nonneg (hnn _) (transition_nn G v hv _),hh⟩,
    fun i => (hin i).trans (hout i).symm⟩
  have hs (e : E) (hp : 0 < x e) : G.src e ∈ C := by
    by_contra hn
    simp [x,μ,hn] at hp
  refine ⟨x,hx,?_,fun e hp => (member_kernel G _ _).mp (hs e hp)⟩
  rw [entropy_identity G v hv hx,←sum_add_distrib]
  conv_rhs => rw [←one_mul (log _),←hh,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rcases (hx.simplex.1 e).eq_or_lt with h0|hp
  · simp [←h0]
  have hn := (hp.trans_le (G.le_out x hx.simplex.1 e)).ne'
  rw [hout] at hn
  have hprob : G.prob x e = transition G v e := by
    rw [Graph.prob,hout]
    exact mul_div_cancel_left₀ _ hn
  rw [root_eq (hs _ hp),hprob,sub_self,mul_zero,add_zero]

end RenewableSelfRevision.Sparse
