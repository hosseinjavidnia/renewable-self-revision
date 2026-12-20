import RenewableSelfRevision.SupplyAudit.Projection

noncomputable section
namespace RenewableSelfRevision.Supply.Projection
open Finset Real Entry Entry.Graph
open scoped Classical
variable {T F S E A J : Type} [Fintype F] [Fintype E] [Fintype T]
  (G : Graph T F) (M : Menu S E A J) (label : F → E)
  (mode : T → S) (stock : T → J → ℝ)
  (hs : ∀ f, M.src (label f) = mode (G.src f))
  (ht : ∀ f, M.dst (label f) = mode (G.dst f))
  (hg : ∀ f j, stock (G.dst f) j ≤ stock (G.src f) j + M.material (label f) j)

include hs ht hg

theorem feasible_pool {y : F → ℝ} (hy : G.Flow y) :
    pool label y ∈ M.flows (Set.range label) := by
  let x := pool label y
  have hc (v : E → ℝ) : ∑ e, x e * v e = ∑ f, y f * v (label f) := collect y label v
  apply M.flows_iff.mpr
  refine ⟨⟨⟨pool_nn label hy.simplex.1,?_⟩,?_⟩,?_,?_⟩
  · simpa only [mul_one,hy.simplex.2] using hc (fun _ => 1)
  · intro i
    let a := fun s : S => if s = i then (1:ℝ) else 0
    have hu := G.conservation y hy (fun k => a (mode k))
    have hd := hc (fun e => a (M.dst e))
    have ho := hc (fun e => a (M.src e))
    simp only [hs,ht] at hd ho
    simpa only [incoming,out,a,x,mul_ite,mul_one,mul_zero] using
      hd.trans (hu.trans ho.symm)
  · intro j
    have hf := G.conservation y hy (fun k => stock k j)
    change 0 ≤ ∑ e, x e * M.material e j
    rw [hc (fun e => M.material e j)]
    have hu := sum_le_sum (s:=univ) fun f _ =>
      mul_le_mul_of_nonneg_left (hg f j) (hy.simplex.1 f)
    simp only [mul_add,sum_add_distrib] at hu
    linarith only [hu,hf]
  · intro e he
    exact sum_eq_zero fun f _ => if_neg (fun h => he ⟨f,h⟩)

theorem block_bound [Nonempty T] [Fintype S] [Fintype A]
    (plan : T → A) (h : G.Irreducible) (o : T)
    (hp : ∀ i e, splitRow G label i e ≤
      if M.rows.src e = (mode i,plan i) then M.p e else 0) :
    let x := pool label (G.edgeFlow 0 h o)
    x ∈ M.flows (Set.range label) ∧
    log (G.block 0 h).eigen.root ≤ M.value x := by
  have hf := G.flow 0 h o
  refine ⟨feasible_pool G M label mode stock hs ht hg hf,?_⟩
  have he : G.entropy (G.edgeFlow 0 h o) = log (G.block 0 h).eigen.root := by
    simpa using G.attaining 0 h o
  refine he.symm.trans_le (entropy_le G M.rows label (fun i => (mode i,plan i)) ?_ hf.simplex.1)
  intro i e
  have hh := hp i e
  dsimp only
  split <;> rename_i hk <;> simp only [hk,if_true,if_false] at hh <;> exact hh

end RenewableSelfRevision.Supply.Projection
