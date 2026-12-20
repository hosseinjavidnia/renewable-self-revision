import RenewableSelfRevision.Supply.Prune
import RenewableSelfRevision.Perron.Analytic

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph Filter Topology Markov Perron
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] [Nonempty S] {G : Graph S E}
  {l x : E → ℝ} {h : G.Irreducible}

theorem exact_edge (hx : G.Flow x)
    (hh : G.entropy x + ∑ e, x e * l e = log (G.block l h).eigen.root) (e : E) :
    G.out x (G.src e) * G.q l h e = x e := by
  rw [G.priced_entropy l h hx] at hh
  have he := (sum_eq_sum_iff_of_le (s:=univ) (fun d _ => G.divergence_term l h hx d)).mp
    (by rw [sum_sub_distrib,G.scale_total l h (G.out x),hx.simplex.2,G.out_total x hx.simplex]
        linarith) e (mem_univ _)
  rcases (hx.simplex.1 e).eq_or_lt with hz|hp
  · rw [←hz,zero_mul,sub_zero] at he
    exact he.symm.trans hz
  have ha := hp.trans_le (G.le_out _ hx.simplex.1 e)
  have ht := G.q_positive l h e
  have hb := (G.prob_pos _ hx.simplex.1 e).mpr hp
  by_contra hn
  have hu : G.q l h e / G.prob x e ≠ 1 := by
    intro hz
    exact hn (by rw [(div_eq_one_iff_eq hb.ne').mp hz,G.reconstruct _ hx.simplex.1])
  have hd := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos ht hb) hu) hp
  rw [log_div ht.ne' hb.ne',he,mul_sub,mul_one] at hd
  rw [prob] at hd
  field_simp at hd
  linarith

theorem stationary_test (hx : G.Flow x)
    (he : ∀ e, G.out x (G.src e) * G.q l h e = x e) (u : S → ℝ) :
    ∑ i, G.out x i * (G.shadow l h).avg u i = ∑ i, G.out x i * u i := by
  calc
    _ = ∑ e, (G.out x (G.src e) * G.q l h e) * u (G.dst e) := by
      change ∑ i, G.out x i * (∑ e, (G.shadow l h).p i e * u (G.dst e)) = _
      simp_rw [G.row l h,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      simp [ite_mul,mul_ite,mul_assoc]
    _ = _ := by
      simp_rw [he]
      rw [G.conservation x hx]
      exact (collect x G.src u).symm

theorem stationary_unique (hx : G.Flow x)
    (he : ∀ e, G.out x (G.src e) * G.q l h e = x e) (o : S) :
    x = G.edgeFlow l h o := by
  let Q := G.shadow l h
  have hm (u : S → ℝ) : ∑ i, G.out x i * u i = Q.mean o u := by
    have hh := stationary_test hx he (Q.solve o u)
    have ht (i : S) : u i = Q.mean o u + (Q.solve o u i - Q.avg (Q.solve o u) i) := by
      rw [Q.poisson]
      ring
    conv => lhs; arg 2; ext i; rw [ht i]
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,G.out_total _ hx.simplex]
    rw [show (∑ i, G.out x i * Q.avg (Q.solve o u) i) = _ from hh,sub_self,add_zero,one_mul]
  have hh (i : S) : G.out x i = Q.weight o i := by
    simpa [Law.point,mul_ite] using hm (Law.point i)
  ext e
  exact (he e).symm.trans (congrArg (· * G.q l h e) (hh _))

theorem exact_stationary (hx : G.Flow x)
    (hh : G.entropy x + ∑ e, x e * l e = log (G.block l h).eigen.root) (o : S) :
    x = G.edgeFlow l h o := stationary_unique hx (exact_edge hx hh) o

theorem derivative (G : Graph S E) (l : E → ℝ) (h : G.Irreducible) (o : S) (Y : E → ℝ) :
    HasDerivAt ((G.block l h).pressure (fun _ => Y))
      (∑ e, G.edgeFlow l h o e * Y e) 0 := by
  have he : (G.block l h).localMean (fun _ => Y) o = ∑ e, G.edgeFlow l h o e * Y e := by
    change (G.shadow l h).mean o (fun i => ∑ e, (G.shadow l h).p i e * Y e) = _
    rw [Law.mean_weight]
    simp_rw [G.row l h,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp [ite_mul,mul_ite,mul_assoc,edgeFlow]
  rw [←he]
  exact ((G.block l h).pressure_zero_regular (fun _ => Y) o).2

end RenewableSelfRevision.Supply
