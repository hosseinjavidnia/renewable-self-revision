import RenewableSelfRevision.Supply.Exhaust

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Finset Matrix Filter Topology
open scoped Classical
variable {S : Type} [Fintype S] (D : Lane S)

def last (u : ℝ) (i : S) :=
  (1-u)*D.b+u*((D.K *ᵥ 1) i + D.d 0 i)

def improvement (i : S) (p : ℝ × ℝ × ℝ) :=
  D.b * D.last p.1 i -
    ((D.K *ᵥ fun j => (1-p.2.1)*D.b + p.2.1*D.last p.1 j) i + D.b*p.2.2)

theorem improvement_eq (hm : D.M = 1) (i : S) :
    D.bypass (D.greedy 1) 1 i - D.draw 1 (D.greedy 1) 1 i =
      D.improvement i (D.u,D.q,D.d 1 i) := by
  have he (i : S) : D.greedy 1 1 i = D.last D.u i := by
    have hh (n : ℕ) : D.fill (D.greedy 0) n = 1 := by
      ext; simp [fill,greedy]
    rw [greedy]
    simp [offerValue,draw,bypass,hh,last]
  have hz (i : S) : D.greedy 1 0 i = D.b := by
    simp [greedy,offerValue,bypass,fill]
    ring
  have hf : D.fill (D.greedy 1) 0 = fun j => (1-D.q)*D.b+D.q*D.last D.u j := by
    funext; simp [fill,hm,he,hz]
  simp [improvement,draw,bypass,hf,fill,hm,he]
  ring_nf; simp

theorem persists (i : S) (hi : 0 < D.d 0 i) :
    ∀ᶠ p in 𝓝 ((1:ℝ),(0:ℝ),(0:ℝ)), 0 < D.improvement i p := by
  have hh : Continuous (D.improvement i) := by
    unfold improvement last mulVec dotProduct
    fun_prop
  have he : 0 < D.improvement i (1,0,0) := by
    simp [improvement,last,mulVec,dotProduct,←sum_mul]
    linarith [mul_pos D.hb hi]
  exact hh.continuousAt.eventually (lt_mem_nhds he)

end RenewableSelfRevision.Supply.Lane
