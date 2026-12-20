import RenewableSelfRevision.Entry.Shadow

/-! The finite variational identity on a reachable irreducible block.
The scalar edge price may already be a pairing of vector mark and price. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph
open Filter Finset Real Markov Perron
open scoped Topology Classical
variable {S E : Type*} [Fintype E] [Fintype S] [Nonempty S]
  (G : Graph S E) (l : E → ℝ) (h : G.Irreducible)

theorem log_q (e : E) :
    log (G.q l h e) = log (G.p e) + l e + log ((G.block l h).eigen.v (G.dst e)) -
      (log (G.block l h).eigen.root + log ((G.block l h).eigen.v (G.src e))) := by
  let L := (G.block l h).eigen
  change log (L.q (G.src e) e) = _
  rw [Block.Eigen.q]
  have hp : (G.block l h).p (G.src e) e = G.p e * exp (l e) := by simp [block]
  rw [hp,log_div (mul_pos (mul_pos (G.pos _) (exp_pos _)) (L.positive _)).ne'
    (mul_pos L.pos (L.positive _)).ne',log_mul (mul_pos (G.pos _) (exp_pos _)).ne'
    (L.positive _).ne',log_mul (G.pos e).ne' (exp_pos _).ne',log_exp,
    log_mul L.pos.ne' (L.positive _).ne']
  rfl

theorem divergence_term {x : E → ℝ} (hx : G.Flow x) (e : E) :
    x e * (log (G.q l h e) - log (G.prob x e)) ≤
      G.out x (G.src e) * G.q l h e - x e := by
  rcases (hx.simplex.1 e).eq_or_lt with hz|hp
  · rw [←hz,zero_mul,sub_zero]
    exact mul_nonneg (G.out_nn x hx.simplex.1 _) (G.q_positive l h _).le
  have hh := hp.trans_le (G.le_out x hx.simplex.1 e)
  have he := G.q_positive l h e
  have hr := (G.prob_pos x hx.simplex.1 e).mpr hp
  rw [←log_div he.ne' hr.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos he hr)) hp.le).trans_eq ?_
  rw [mul_sub,mul_one,prob]
  field_simp

theorem priced_entropy {x : E → ℝ} (hx : G.Flow x) :
    G.entropy x + ∑ e, x e * l e = log (G.block l h).eigen.root +
      ∑ e, x e * (log (G.q l h e) - log (G.prob x e)) := by
  have he := G.conservation x hx (fun i => log ((G.block l h).eigen.v i))
  have hh : ∑ e, x e * log (G.block l h).eigen.root = log (G.block l h).eigen.root := by
    rw [←sum_mul,hx.simplex.2,one_mul]
  have h1 : G.entropy x = G.objective x := (G.objective_eq x hx.simplex.1).symm
  rw [h1,objective]
  simp only [score,G.log_q l h,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  linarith

theorem upper_price {x : E → ℝ} (hx : G.Flow x) :
    G.entropy x + ∑ e, x e * l e ≤ log (G.block l h).eigen.root := by
  rw [G.priced_entropy l h hx]
  have hh := sum_le_sum (s := univ) (fun e _ => G.divergence_term l h hx e)
  rw [sum_sub_distrib,G.scale_total l h (G.out x),hx.simplex.2,G.out_total x hx.simplex,
    sub_self] at hh
  exact add_le_of_nonpos_right hh

theorem attaining (o : S) :
    G.entropy (G.edgeFlow l h o) + ∑ e, G.edgeFlow l h o e * l e =
      log (G.block l h).eigen.root := by
  rw [G.priced_entropy l h (G.flow l h o)]
  simp [G.prob_flow l h o]

theorem variational :
    IsGreatest ((fun x => G.entropy x + ∑ e, x e * l e) '' {x | G.Flow x})
      (log (G.block l h).eigen.root) := by
  let o := Classical.arbitrary S
  refine ⟨⟨_,G.flow l h o,G.attaining l h o⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact G.upper_price l h hx

end RenewableSelfRevision.Entry.Graph
