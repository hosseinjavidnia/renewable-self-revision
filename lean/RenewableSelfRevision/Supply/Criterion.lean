import RenewableSelfRevision.Supply.Stationary

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph Filter Topology Markov Perron
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] [Nonempty S] {G : Graph S E}
  {l x : E → ℝ} {h : G.Irreducible}

def leftPrice (G : Graph S E) (h : G.Irreducible) (o i : S) :=
  (G.shadow 0 h).weight o i / (G.block 0 h).eigen.v i

theorem norm_price (G : Graph S E) (h : G.Irreducible) (o : S) :
    ∑ i, leftPrice G h o i * (G.block 0 h).eigen.v i = 1 := by
  simp [leftPrice,div_mul_cancel₀ _ ((G.block 0 h).eigen.positive _).ne',Law.weight_sum]

theorem normalized (G : Graph S E) (h : G.Irreducible) (o : S) (e : E) :
    G.edgeFlow 0 h o e = leftPrice G h o (G.src e) * G.p e *
      (G.block 0 h).eigen.v (G.dst e) / (G.block 0 h).eigen.root := by
  let L := (G.block 0 h).eigen
  change (G.shadow 0 h).weight o (G.src e) * L.q (G.src e) e = _
  rw [Block.Eigen.q,show (G.block 0 h).p (G.src e) e = G.p e by simp [block]]
  unfold leftPrice
  change _ * (_ * (G.block 0 h).eigen.v (G.dst e) / _) = _
  ring

theorem left_price (G : Graph S E) (h : G.Irreducible) (o j : S) :
    G.incoming (fun e => leftPrice G h o (G.src e) * G.p e) j =
      (G.block 0 h).eigen.root * leftPrice G h o j := by
  let L := (G.block 0 h).eigen
  have he := (G.flow 0 h o).balanced j
  have hh : G.out (G.edgeFlow 0 h o) j = leftPrice G h o j * L.v j := by
    rw [leftPrice,div_mul_cancel₀ _ (L.positive _).ne']
    exact G.row_scale 0 h _ _
  rw [hh] at he
  apply mul_right_cancel₀ (L.positive j).ne'
  calc
    _ = L.root * G.incoming (G.edgeFlow 0 h o) j := by
      rw [incoming,incoming,sum_mul,mul_sum]
      refine sum_congr rfl fun e _ => ?_
      split
      next h' =>
        rw [normalized,h',mul_div_cancel₀ _ L.pos.ne']
      simp
    _ = _ := by rw [he,mul_assoc]

namespace Menu
variable {J : Type} {M : Menu S E Unit J}

omit [Nonempty S] in
theorem singleton (M : Menu S E Unit J) (x : E → ℝ) :
    M.value x = M.toGraph.entropy x := by
  simp [value,entropy,rows,Fintype.sum_prod_type,out]

theorem fixed_unmetered (M : Menu S E Unit J) (h : M.toGraph.Irreducible) (o : S) :
    M.zeroCost o 0 ≤ (M.toGraph.block 0 h).eigen.root := by
  rcases (M.zeroCost_is o 0).1 with hz|⟨x,⟨⟨D,_,hx⟩,_⟩,he⟩
  · exact hz.trans_le (M.toGraph.block _ _).eigen.pos.le
  dsimp only at he
  rw [←he,singleton,←le_log_iff_exp_le (M.toGraph.block 0 h).eigen.pos]
  simpa using M.toGraph.upper_price 0 h (M.flows_iff.mp hx).1

theorem fixed_criterion (M : Menu S E Unit J) (h : M.toGraph.Irreducible) (o : S) :
    M.zeroCost o 0 = (M.toGraph.block 0 h).eigen.root ↔
      0 ≤ mean M.material (M.toGraph.edgeFlow 0 h o) := by
  constructor
  · intro hh
    rcases (M.zeroCost_is o 0).1 with hz|⟨x,⟨⟨D,_,hx⟩,_⟩,he⟩
    · exact False.elim ((M.toGraph.block 0 h).eigen.pos.ne' (hh.symm.trans hz))
    dsimp only at he
    rw [hh,singleton] at he
    have hu := M.flows_iff.mp hx
    have he' : M.toGraph.entropy x + ∑ e, x e * (0 : E → ℝ) e =
        log (M.toGraph.block 0 h).eigen.root := by simp [←he]
    rw [←exact_stationary hu.1 he' o]
    exact hu.2.1
  intro hh
  have hf : M.toGraph.edgeFlow 0 h o ∈ M.flows Set.univ :=
    M.flows_iff.mpr ⟨M.toGraph.flow 0 h o,hh,by simp⟩
  have hg : M.Sector o Set.univ := by
    obtain ⟨e,he⟩ := h.live o
    refine ⟨⟨o,⟨e,trivial,he⟩,reaches.refl ..⟩,?_,⟨_,hf,?_⟩⟩
    · intro i j _ _
      obtain ⟨w,hw⟩ := h.reach i j
      exact ⟨_,hw,by simp⟩
    exact fun a _ => mul_pos (Law.weight_pos ..) (M.toGraph.q_positive ..)
  apply le_antisymm (M.fixed_unmetered h o)
  refine (M.zeroCost_is o 0).2 (Or.inr ⟨_,⟨⟨_,hg,hf⟩,quota_zero _⟩,?_⟩)
  dsimp only
  rw [singleton,show M.toGraph.entropy (M.toGraph.edgeFlow 0 h o) = log (M.toGraph.block 0 h).eigen.root by
    simpa using M.toGraph.attaining 0 h o,exp_log (M.toGraph.block 0 h).eigen.pos]

end Menu
end RenewableSelfRevision.Supply
